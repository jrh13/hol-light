(* ========================================================================= *)
(* Cohomology of groups.                                                     *)
(*                                                                           *)
(* The cohomology H^n(G,M) of a group G with coefficients in a G-module M    *)
(* over a commutative ring r (group_module r G M act of                      *)
(* Algebra/group_modules.ml), by inhomogeneous cochains (Serre, Local        *)
(* Fields; Brown, Cohomology of Groups; Neukirch-Schmidt-Wingberg,           *)
(* Cohomology of Number Fields). The n-cochains, the functions of n-tuples   *)
(* of elements of G with values in M, form the module group_cochains G M n,  *)
(* with the coboundary group_coboundary G M act n to degree n + 1, and       *)
(* group_cohomology G M act n is the quotient module of the cocycles         *)
(* (group_cocycles) by the coboundaries (group_coboundaries): a module over  *)
(* r, whose elements are the classes group_cohomology_class G M act n c of   *)
(* the cocycles c.                                                           *)
(*                                                                           *)
(* An n-tuple is a function num->K of which only the values at 0..n-1 count, *)
(* so that the cochains of all degrees have one type and form a cochain      *)
(* complex in the sense of Algebra/cochain_complexes.ml; a 1-cochain is      *)
(* applied to \i. g, a 2-cochain to \i. if i = 0 then g else h. The          *)
(* cohomology of a subgroup h is that of subgroup_generated G h, and a       *)
(* quotient group G/N acts on the N-invariants of M by group_quotient_action *)
(* act. The group of a module is written multiplicatively, as in             *)
(* Algebra/modules.ml; the comments write it additively.                     *)
(*                                                                           *)
(* Main results: H^0(G,M) is the module of invariants (GROUP_COHOMOLOGY_0)   *)
(* and H^1(G,M) the crossed homomorphisms modulo the principal ones          *)
(* (GROUP_COHOMOLOGY_1); the long exact sequence of a short exact sequence   *)
(* of G-modules (GROUP_COHOMOLOGY_LONG_EXACT_SEQUENCE); the maps induced by  *)
(* a homomorphism of groups with a compatible map of modules, among them     *)
(* restriction, inflation and conjugation; the inflation-restriction         *)
(* sequence in degree 1, and in degree 2 when H^1 of the normal subgroup is  *)
(* trivial (GROUP_COHOMOLOGY_INFLATION_RESTRICTION_1,                        *)
(* GROUP_COHOMOLOGY_INFLATION_RESTRICTION_2); the order of a finite group    *)
(* annihilates its cohomology in positive degrees                            *)
(* (GROUP_COHOMOLOGY_POW_CARD); co-induced modules have trivial cohomology   *)
(* in positive degrees, which gives dimension shifting                       *)
(* (GROUP_DIMENSION_SHIFT), Shapiro's lemma in every degree (GROUP_SHAPIRO)  *)
(* and a corestriction with cor o res = [G:h] in every degree                *)
(* (GROUP_COHOMOLOGY_CORESTRICTION_RESTRICTION).                             *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/cochain_complexes.ml";;
needs "Algebra/group_modules.ml";;

(* ------------------------------------------------------------------------- *)
(* Tuples of every length in one type. An n-tuple of elements of G is a      *)
(* function num->K whose values at 0..n-1 lie in G (group_tuples G n); the   *)
(* other values are ignored, so that the 1-tuple (g) can be written \i. g    *)
(* and the pair (g,h) as \i. if i = 0 then g else h. group_tuple_merge G k t *)
(* multiplies the entries k and k + 1 and shifts the rest down; with t o     *)
(* SUC, which drops the first entry, these are the faces of the bar          *)
(* construction. They satisfy the simplicial identities: merging k after     *)
(* merging l + 1 is merging l after merging k, for k < l as functions and    *)
(* for k = l by associativity, when the three entries from k on lie in G.    *)
(* group_tuple_cons x t is the tuple (x,t_0,t_1,...).                        *)
(* ------------------------------------------------------------------------- *)

let group_tuples = new_definition
 `group_tuples (G:K group) n =
        {t:num->K | !i. i < n ==> t i IN group_carrier G}`;;

let IN_GROUP_TUPLES = prove
 (`!G n (t:num->K).
        t IN group_tuples G n <=> !i. i < n ==> t i IN group_carrier G`,
  REWRITE_TAC[group_tuples; IN_ELIM_THM]);;

let GROUP_TUPLES_AGREE = prove
 (`!G n (s:num->K) t.
        (!i. i < n ==> s i = t i)
        ==> (s IN group_tuples G n <=> t IN group_tuples G n)`,
  SIMP_TAC[IN_GROUP_TUPLES]);;

let GROUP_TUPLES_0 = prove
 (`!G:K group. group_tuples G 0 = (:num->K)`,
  REWRITE_TAC[EXTENSION; IN_GROUP_TUPLES; IN_UNIV; CONJUNCT1 LT]);;

let GROUP_TUPLES_SUC = prove
 (`!G n (t:num->K).
        t IN group_tuples G (SUC n) <=>
        t 0 IN group_carrier G /\ (t o SUC) IN group_tuples G n`,
  REWRITE_TAC[IN_GROUP_TUPLES; o_THM] THEN REPEAT GEN_TAC THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[LT_0; LT_SUC] THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[LT_SUC]);;

let GROUP_TUPLES_PAIR = prove
 (`!G g h:K.
        (\i:num. if i = 0 then g else h) IN group_tuples G 2 <=>
        g IN group_carrier G /\ h IN group_carrier G`,
  REWRITE_TAC[IN_GROUP_TUPLES;
              ARITH_RULE `(i:num) < 2 <=> i = 0 \/ i = 1`] THEN
  REWRITE_TAC[TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`] THEN
  REWRITE_TAC[FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  REWRITE_TAC[ARITH_RULE `~((1:num) = 0)`]);;

let GROUP_TUPLES_ADD = prove
 (`!G m n (t:num->K).
        t IN group_tuples G (m + n)
        ==> t IN group_tuples G m /\ (\i. t(m + i)) IN group_tuples G n`,
  REWRITE_TAC[IN_GROUP_TUPLES] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let GROUP_TUPLES_UPDATE = prove
 (`!G m (s:num->K) g.
        s IN group_tuples G m /\ g IN group_carrier G
        ==> (\i. if i = m then g else s i) IN group_tuples G (SUC m)`,
  REWRITE_TAC[IN_GROUP_TUPLES] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let GROUP_TUPLES_COMPOSE = prove
 (`!G' G (p:L->K) n t.
        group_homomorphism (G',G) p /\ t IN group_tuples G' n
        ==> p o t IN group_tuples G n`,
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; IN_GROUP_TUPLES;
              o_THM] THEN
  MESON_TAC[]);;

let group_tuple_merge = new_definition
 `group_tuple_merge (G:K group) k (t:num->K) =
        \i. if i < k then t i
            else if i = k then group_mul G (t k) (t(SUC k))
            else t(SUC i)`;;

let GROUP_TUPLE_MERGE_IN_GROUP_TUPLES = prove
 (`!G n k (t:num->K).
        t IN group_tuples G (SUC n)
        ==> group_tuple_merge G k t IN group_tuples G n`,
  REWRITE_TAC[IN_GROUP_TUPLES; group_tuple_merge] THEN REPEAT STRIP_TAC THEN
  REPEAT COND_CASES_TAC THEN
  TRY(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let GROUP_TUPLE_MERGE_AGREE = prove
 (`!G n k (s:num->K) t.
        (!i. i < SUC n ==> s i = t i)
        ==> !i. i < n
                ==> group_tuple_merge G k s i = group_tuple_merge G k t i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[group_tuple_merge] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  TRY BINOP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let GROUP_TUPLE_MERGE_SHIFT = prove
 (`(!G (t:num->K).
        group_tuple_merge G 0 t 0 = group_mul G (t 0) (t 1) /\
        group_tuple_merge G 0 t o SUC = (t o SUC) o SUC) /\
   (!G k (t:num->K).
        group_tuple_merge G (SUC k) t 0 = t 0 /\
        group_tuple_merge G (SUC k) t o SUC =
        group_tuple_merge G k (t o SUC))`,
  REWRITE_TAC[FUN_EQ_THM; group_tuple_merge; o_THM; LT_SUC; SUC_INJ; LT_0;
              NOT_SUC; ONE; LT_REFL; CONJUNCT1 LT]);;

let GROUP_TUPLE_MERGE_MERGE_LT = prove
 (`!G k l (t:num->K).
        k < l
        ==> group_tuple_merge G k (group_tuple_merge G (SUC l) t) =
            group_tuple_merge G l (group_tuple_merge G k t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; group_tuple_merge] THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[LT_SUC; SUC_INJ] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[LT_SUC; SUC_INJ]) THEN
  TRY(MATCH_MP_TAC(TAUT `F ==> p`) THEN ASM_ARITH_TAC));;

let GROUP_TUPLE_MERGE_MERGE_EQ = prove
 (`!G k (t:num->K).
        t k IN group_carrier G /\ t(SUC k) IN group_carrier G /\
        t(SUC(SUC k)) IN group_carrier G
        ==> group_tuple_merge G k (group_tuple_merge G (SUC k) t) =
            group_tuple_merge G k (group_tuple_merge G k t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; group_tuple_merge] THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[LT_SUC; SUC_INJ; LT_REFL] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[LT_SUC; SUC_INJ; LT_REFL]) THEN
  TRY(MATCH_MP_TAC(TAUT `F ==> p`) THEN ASM_ARITH_TAC) THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC]);;

let GROUP_TUPLE_MERGE_MERGE = prove
 (`!G n (h:(num->K)->B) t k l.
        (!s s'. (!i. i < n ==> s i = s' i) ==> h s = h s') /\
        t IN group_tuples G (SUC(SUC n)) /\ k <= l
        ==> h(group_tuple_merge G k (group_tuple_merge G (SUC l) t)) =
            h(group_tuple_merge G l (group_tuple_merge G k t))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k:num < l` THENL
   [ASM_SIMP_TAC[GROUP_TUPLE_MERGE_MERGE_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `l:num = k` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `k:num < n` THENL
   [AP_TERM_TAC THEN MATCH_MP_TAC GROUP_TUPLE_MERGE_MERGE_EQ THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_TUPLES]) THEN
    REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[group_tuple_merge] THEN
    SUBGOAL_THEN `i < k /\ i < SUC k` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]]);;

(* The faces of a tuple whose entry m + 1 is replaced by g, for the sums     *)
(* over the last entry of a cochain.                                         *)
let GROUP_TUPLE_MERGE_UPDATE = prove
 (`!G m (t:num->K) g.
        (\i. if i = SUC m then g else t i) o SUC =
        (\i. if i = m then g else (t o SUC) i) /\
        (!k. k < m
             ==> group_tuple_merge G k (\i. if i = SUC m then g else t i) =
                 (\i. if i = m then g else group_tuple_merge G k t i)) /\
        (!i. i < SUC m
             ==> group_tuple_merge G m (\i. if i = SUC m then g else t i) i =
                 (if i = m then group_mul G (t m) g else t i)) /\
        (!i. i < SUC m
             ==> group_tuple_merge G (SUC m)
                  (\i. if i = SUC m then g else t i) i =
                 t i)`,
  REWRITE_TAC[FUN_EQ_THM; o_THM; group_tuple_merge; SUC_INJ] THEN
  REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SUC_INJ]) THEN
  ASM_ARITH_TAC);;

let GROUP_TUPLE_MERGE_COMPOSE = prove
 (`!G' G (p:L->K) n k t i.
        group_homomorphism (G',G) p /\ t IN group_tuples G' (SUC n) /\
        i < n
        ==> p(group_tuple_merge G' k t i) = group_tuple_merge G k (p o t) i`,
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; IN_GROUP_TUPLES;
              group_tuple_merge; o_THM] THEN
  REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let group_tuple_cons = new_definition
 `group_tuple_cons (x:K) (t:num->K) = \i. if i = 0 then x else t(i - 1)`;;

let GROUP_TUPLE_CONS = prove
 (`(!x (t:num->K). group_tuple_cons x t 0 = x) /\
   (!x (t:num->K). group_tuple_cons x t o SUC = t) /\
   (!G n x (t:num->K).
        group_tuple_cons x t IN group_tuples G (SUC n) <=>
        x IN group_carrier G /\ t IN group_tuples G n)`,
  MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_tuple_cons];
    REWRITE_TAC[group_tuple_cons; FUN_EQ_THM; o_THM; NOT_SUC; SUC_SUB1];
    STRIP_TAC THEN ASM_REWRITE_TAC[GROUP_TUPLES_SUC]]);;

let GROUP_TUPLE_MERGE_TUPLE_CONS = prove
 (`(!G x (t:num->K).
        group_tuple_merge G 0 (group_tuple_cons x t) =
        group_tuple_cons (group_mul G x (t 0)) (t o SUC)) /\
   (!G k x (t:num->K).
        group_tuple_merge G (SUC k) (group_tuple_cons x t) =
        group_tuple_cons x (group_tuple_merge G k t))`,
  REWRITE_TAC[group_tuple_merge; group_tuple_cons; FUN_EQ_THM; o_THM] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `x':num` num_CASES) THEN
  REWRITE_TAC[NOT_SUC; SUC_SUB1; LT_0; LT_SUC; SUC_INJ; LT; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* Alternating sums in an abelian group, for the coboundary: the sum over k  *)
(* <= n of (-1)^(k+1) x_k, with the sign written as group_inv for even k.    *)
(* Such a sum is additive in the family x, commutes with homomorphisms, and  *)
(* changes by the sign (-1)^p when the signs are shifted by p.               *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_SUM_SIGNED_MUL = prove
 (`!G n (a:num->A) b.
        abelian_group G /\
        (!k. k <= n ==> a k IN group_carrier G /\ b k IN group_carrier G)
        ==> group_sum G (0..n)
              (\k. if EVEN k then group_inv G (group_mul G (a k) (b k))
                   else group_mul G (a k) (b k)) =
            group_mul G
             (group_sum G (0..n)
               (\k. if EVEN k then group_inv G (a k) else a k))
             (group_sum G (0..n)
               (\k. if EVEN k then group_inv G (b k) else b k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `0..n`;
                 `\k. if EVEN k then group_inv G ((a:num->A) k) else a k`;
                 `\k. if EVEN k then group_inv G ((b:num->A) k) else b k`]
         ABELIAN_GROUP_SUM_MUL) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_NUMSEG; LE_0] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV_MUL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ABELIAN_GROUP_MUL_AC]) THEN
  ASM_SIMP_TAC[GROUP_INV]);;

let ABELIAN_GROUP_SUM_SIGNED_HOMOMORPHIC_IMAGE = prove
 (`!G H n (h:A->B) (a:num->A).
        abelian_group G /\ abelian_group H /\ group_homomorphism (G,H) h /\
        (!k. k <= n ==> a k IN group_carrier G)
        ==> h(group_sum G (0..n)
                (\k. if EVEN k then group_inv G (a k) else a k)) =
            group_sum H (0..n)
              (\k. if EVEN k then group_inv H (h(a k)) else h(a k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `h:A->B`; `0..n`;
                 `\k. if EVEN k then group_inv G ((a:num->A) k) else a k`]
         GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_NUMSEG; LE_0] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[IN_NUMSEG; LE_0; o_THM] THEN DISCH_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  ASM_SIMP_TAC[]);;

let ABELIAN_GROUP_SUM_SIGNED_OFFSET = prove
 (`!G p n (x:num->A).
        abelian_group G /\ (!k. k <= n ==> x k IN group_carrier G)
        ==> group_sum G (0..n)
              (\k. if EVEN(p + k) then group_inv G (x k) else x k) =
            if EVEN p
            then group_sum G (0..n)
                  (\k. if EVEN k then group_inv G (x k) else x k)
            else group_inv G
                  (group_sum G (0..n)
                    (\k. if EVEN k then group_inv G (x k) else x k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EVEN_ADD] THEN
  ASM_CASES_TAC `EVEN p` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`G:A group`; `0..n`;
    `\k. if EVEN k then group_inv G ((x:num->A) k) else x k`]
   ABELIAN_GROUP_SUM_INV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..n` THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN SET_TAC[];
      REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV]];
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `EVEN i` THEN ASM_SIMP_TAC[GROUP_INV_INV]]);;

(* ------------------------------------------------------------------------- *)
(* Inhomogeneous cochains. group_cochains G M n is the module C^n(G,M) of    *)
(* the functions f on num->K that have values in M on the n-tuples of G,     *)
(* depend only on the entries 0..n-1, and are EXTENSIONAL outside the        *)
(* n-tuples; the operations are pointwise on the n-tuples. All degrees share *)
(* one type, so that the complex and its exact sequences need no change of   *)
(* type.                                                                     *)
(* ------------------------------------------------------------------------- *)

let group_cochains = new_definition
 `group_cochains (G:K group) (M:B group#(A->B->B)) n =
        module_on (product_module (group_tuples G n) (\t. M))
         {f | f IN EXTENSIONAL (group_tuples G n) /\
              (!t. t IN group_tuples G n ==> f t IN group_carrier(FST M)) /\
              !s t. (!i. i < n ==> s i = t i) ==> f s = f t}`;;

let RESTRICTION_GROUP_COCHAIN = prove
 (`!(G:K group) (H:B group) n (h:(num->K)->B).
        (!t. t IN group_tuples G n ==> h t IN group_carrier H) /\
        (!s t. s IN group_tuples G n /\ t IN group_tuples G n /\
               (!i. i < n ==> s i = t i) ==> h s = h t)
        ==> RESTRICTION (group_tuples G n) h IN EXTENSIONAL
          (group_tuples G n) /\
            (!t. t IN group_tuples G n
                 ==> RESTRICTION (group_tuples G n) h t IN group_carrier H) /\
            (!s t. (!i. i < n ==> s i = t i)
                   ==> RESTRICTION (group_tuples G n) h s =
                       RESTRICTION (group_tuples G n) h t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_TUPLES_AGREE th]) THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[GROUP_TUPLES_AGREE]);;

let GROUP_COCHAINS = prove
 (`!(G:K group) (M:B group#(A->B->B)) n.
        group_carrier(FST(group_cochains G M n)) =
          {f | f IN EXTENSIONAL (group_tuples G n) /\
               (!t. t IN group_tuples G n ==> f t IN group_carrier(FST M)) /\
               !s t. (!i. i < n ==> s i = t i) ==> f s = f t} /\
        group_id(FST(group_cochains G M n)) =
          RESTRICTION (group_tuples G n) (\t. group_id(FST M)) /\
        group_inv(FST(group_cochains G M n)) =
          (\f. RESTRICTION (group_tuples G n)
                 (\t. group_inv (FST M) (f t))) /\
        group_mul(FST(group_cochains G M n)) =
          (\f g. RESTRICTION (group_tuples G n)
                   (\t. group_mul (FST M) (f t) (g t))) /\
        SND(group_cochains G M n) =
          (\a f. RESTRICTION (group_tuples G n) (\t. SND M a (f t)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`G:K group`; `H:B group`; `e:A->B->B`; `n:num`] THEN
  REWRITE_TAC[group_cochains; module_on; product_module] THEN
  ABBREV_TAC
   `S = {f:(num->K)->B | f IN EXTENSIONAL (group_tuples G n) /\
             (!t. t IN group_tuples G n ==> f t IN group_carrier H) /\
             !s t. (!i. i < n ==> s i = t i) ==> f s = f t}` THEN
  REWRITE_TAC[FST; SND; CONJUNCT2 SUBGROUP_GENERATED; PRODUCT_GROUP] THEN
  MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
  EXPAND_TAC "S" THEN
  REWRITE_TAC[subgroup_of; PRODUCT_GROUP; SUBSET; IN_ELIM_THM;
              IN_CARTESIAN_PRODUCT] THEN
  REWRITE_TAC[MESON[IN] `!s (f:(num->K)->B).
                EXTENSIONAL s f <=> f IN EXTENSIONAL s`] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL]; ALL_TAC] THEN
  CONJ_TAC THENL [SIMP_TAC[RESTRICTION; GROUP_ID]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_TUPLES_AGREE th]);
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  ASM_SMT_TAC[]);;

let MODULE_GROUP_COCHAINS = prove
 (`!r (G:K group) (M:B group#(A->B->B)) n.
        module r M ==> module r (group_cochains G M n)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `H:B group`; `e:A->B->B`; `n:num`] THEN
  DISCH_TAC THEN
  REWRITE_TAC[group_cochains; module_on; product_module; FST; SND] THEN
  MATCH_MP_TAC MODULE_SUBMODULE THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `group_tuples (G:K group) n`;
                   `\t:num->K. (H:B group),(e:A->B->B)`]
                  MODULE_PRODUCT_MODULE) THEN
    ASM_REWRITE_TAC[product_module; FST; SND];
    ALL_TAC] THEN
  REWRITE_TAC[SUBMODULE_PAIR] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `(H:B group,e:A->B->B)`; `n:num`]
                  GROUP_COCHAINS) THEN
    REWRITE_TAC[group_cochains; module_on; FST_PRODUCT_MODULE] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN
    CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MODULE_ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]]);;

let IN_GROUP_COCHAINS = prove
 (`!(G:K group) (M:B group#(A->B->B)) n f.
        f IN group_carrier(FST(group_cochains G M n)) <=>
        f IN EXTENSIONAL (group_tuples G n) /\
        (!t. t IN group_tuples G n ==> f t IN group_carrier(FST M)) /\
        !s t. (!i. i < n ==> s i = t i) ==> f s = f t`,
  REWRITE_TAC[GROUP_COCHAINS; IN_ELIM_THM]);;

let GROUP_COCHAINS_EQ = prove
 (`!(G:K group) (M:B group#(A->B->B)) n c c'.
        c IN group_carrier(FST(group_cochains G M n)) /\
        c' IN group_carrier(FST(group_cochains G M n)) /\
        (!t. t IN group_tuples G n ==> c t = c' t)
        ==> c = c'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; FUN_EQ_THM] THEN MESON_TAC[]);;

let GROUP_COCHAINS_VALUE = prove
 (`!G (M:B group#(A->B->B)) n f (t:num->K).
        f IN group_carrier(FST(group_cochains G M n)) /\ t IN group_tuples G n
        ==> f t IN group_carrier(FST M)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_cochains; module_on; FST_PRODUCT_MODULE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
    GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET)) THEN
  ASM_SIMP_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT]);;

let GROUP_COCHAINS_DIV_APPLY = prove
 (`!(G:K group) (M:B group#(A->B->B)) n u v t.
        t IN group_tuples G n
        ==> group_div (FST(group_cochains G M n)) u v t =
            group_div (FST M) (u t) (v t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[group_div; GROUP_COCHAINS] THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

let GROUP_COCHAINS_POW = prove
 (`!(G:K group) (M:B group#(A->B->B)) n c k.
        group_pow (FST(group_cochains G M n)) c k =
        RESTRICTION (group_tuples G n) (\t. group_pow (FST M) (c t) k)`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; GROUP_COCHAINS] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION]);;

let MODULE_HOMOMORPHISM_GROUP_COCHAINS_EVAL = prove
 (`!r G (M:B group#(A->B->B)) n (t:num->K).
        t IN group_tuples G n
        ==> module_homomorphism r (group_cochains G M n,M) (\f. f t)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  REWRITE_TAC[GROUP_COCHAINS] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; RESTRICTION]);;

let FINITE_GROUP_COCHAINS = prove
 (`!G (M:B group#(A->B->B)) n.
        FINITE(group_carrier G) /\ FINITE(group_carrier(FST M))
        ==> FINITE(group_carrier(FST(group_cochains (G:K group) M n)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `T0 = {t:num->K | (!i. (i:num) < n ==> t i IN group_carrier G) /\
                     (!i. ~((i:num) < n) ==> t i = ARB)}` THEN
  SUBGOAL_THEN `FINITE(T0:(num->K)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "T0" THEN
    MP_TAC(INST [`ARB:K`,`d:K`]
     (ISPECL [`{i:num | i < n}`; `group_carrier(G:K group)`]
             FINITE_FUNSPACE)) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier(FST(group_cochains (G:K group)
                                 (M:B group#(A->B->B)) n))
        ==> (\t:num->K. if t IN group_tuples G n
                        then RESTRICTION T0 c
                               (\i. if (i:num) < n then t i else ARB)
                        else ARB) = c`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:(num->K)->B` THEN REWRITE_TAC[IN_GROUP_COCHAINS] THEN
    STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:num->K` THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `(\i. if (i:num) < n then (t:num->K) i else ARB) IN T0`
       (fun th -> REWRITE_TAC[RESTRICTION; th]) THENL
       [EXPAND_TAC "T0" THEN
        UNDISCH_TAC `(t:num->K) IN group_tuples G n` THEN
        SIMP_TAC[IN_GROUP_TUPLES; IN_ELIM_THM];
        CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN SIMP_TAC[]];
      UNDISCH_TAC `(c:(num->K)->B) IN EXTENSIONAL (group_tuples G n)` THEN
      REWRITE_TAC[IN_EXTENSIONAL] THEN
      DISCH_THEN(MP_TAC o SPEC `t:num->K`) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(RESTRICTION (T0:(num->K)->bool)):((num->K)->B)->(num->K)->B`;
    `group_carrier(FST(group_cochains (G:K group) (M:B group#(A->B->B)) n))`]
   FINITE_IMAGE_INJ_EQ) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c1:(num->K)->B`; `c2:(num->K)->B`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `c2:(num->K)->B` th) THEN
      MP_TAC(SPEC `c1:(num->K)->B` th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl))] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{f:(num->K)->B |
       (!t. t IN T0 ==> f t IN group_carrier(FST(M:B group#(A->B->B)))) /\
       (!t. ~(t IN T0) ==> f t = ARB)}` THEN
  ASM_SIMP_TAC[FINITE_FUNSPACE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  X_GEN_TAC `c:(num->K)->B` THEN STRIP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; RESTRICTION] THEN SIMP_TAC[] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `(t:num->K) IN T0` THEN EXPAND_TAC "T0" THEN
  SIMP_TAC[IN_GROUP_TUPLES; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The coboundary d: C^n -> C^(n+1):                                         *)
(*                                                                           *)
(*   (df)(g_0,...,g_n) =                                                     *)
(*     g_0 f(g_1,...,g_n) +                                                  *)
(*     sum_(k=0..n) (-1)^(k+1) f(g_0,...,g_k g_(k+1),...,g_n),               *)
(*                                                                           *)
(* where the term k = n is f(g_0,...,g_(n-1)), since f ignores the entry n.  *)
(* It is r-linear, and d o d = 0: in d(df) the two action terms cancel by    *)
(* g_0 (g_1 x) = (g_0 g_1) x, the action term against the merges of df by    *)
(* shifting, and the double sum of merges by pairing (k,l) for k <= l with   *)
(* (l + 1,k), by the simplicial identities. So the modules of cochains with  *)
(* the coboundaries form a cochain complex.                                  *)
(* ------------------------------------------------------------------------- *)

let group_coboundary = new_definition
 `group_coboundary (G:K group) (M:B group#(A->B->B)) (act:K->B->B) n
                   (f:(num->K)->B) =
        RESTRICTION (group_tuples G (SUC n))
         (\t. group_mul (FST M) (act (t 0) (f (t o SUC)))
               (group_sum (FST M) (0..n)
                 (\k. if EVEN k
                      then group_inv (FST M) (f(group_tuple_merge G k t))
                      else f(group_tuple_merge G k t))))`;;

let GROUP_COBOUNDARY_APPLY = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) n f t.
        t IN group_tuples G (SUC n)
        ==> group_coboundary G M act n f t =
            group_mul (FST M) (act (t 0) (f (t o SUC)))
             (group_sum (FST M) (0..n)
               (\k. if EVEN k
                    then group_inv (FST M) (f(group_tuple_merge G k t))
                    else f(group_tuple_merge G k t)))`,
  SIMP_TAC[group_coboundary; RESTRICTION]);;

let GROUP_COBOUNDARY_EQ = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) n f g.
        (!t. t IN group_tuples G n ==> f t = g t)
        ==> group_coboundary G M act n f = group_coboundary G M act n g`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_coboundary; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_TUPLES_SUC]) THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  REWRITE_TAC[IN_NUMSEG; LE_0] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_TUPLE_MERGE_IN_GROUP_TUPLES]);;

let GROUP_COBOUNDARY_IN_GROUP_COCHAINS = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n f.
        group_module r G M act /\
        f IN group_carrier(FST(group_cochains G M n))
        ==> group_coboundary G M act n f IN
            group_carrier(FST(group_cochains G M (SUC n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_COCHAINS]) THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  REWRITE_TAC[group_coboundary] THEN
  MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_TUPLES_SUC]) THEN
    BETA_TAC THEN MATCH_MP_TAC GROUP_MUL THEN REWRITE_TAC[GROUP_SUM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:num->K`; `t:num->K`] THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN BINOP_TAC THENL
   [BINOP_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
      FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[o_THM] THEN
      REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `f(group_tuple_merge (G:K group) k s):B = f(group_tuple_merge G k t)`
     (fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC GROUP_TUPLE_MERGE_AGREE THEN ASM_REWRITE_TAC[]]);;

let MODULE_HOMOMORPHISM_GROUP_COBOUNDARY = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n.
        group_module r G M act
        ==> module_homomorphism r
             (group_cochains G M n,group_cochains G M (SUC n))
             (group_coboundary G M act n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COBOUNDARY_IN_GROUP_COCHAINS THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_COCHAINS; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:(num->K)->B`; `y:(num->K)->B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_coboundary (G:K group) (M:B group#(A->B->B)) (act:K->B->B) n
        (RESTRICTION (group_tuples G n)
           (\t. group_mul (FST M) ((x:(num->K)->B) t) (y t))) =
      group_coboundary G M act n (\t. group_mul (FST M) (x t) (y t))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_COBOUNDARY_EQ THEN SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    REWRITE_TAC[group_coboundary; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_TUPLES_SUC]) THEN
    SUBGOAL_THEN
     `!k. k <= n
          ==> (x:(num->K)->B)(group_tuple_merge (G:K group) k t) IN
              group_carrier(FST(M:B group#(A->B->B))) /\
              (y:(num->K)->B)(group_tuple_merge G k t) IN group_carrier(FST M)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_TUPLE_MERGE_IN_GROUP_TUPLES]; ALL_TAC] THEN
    MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `n:num`;
                   `\k. (x:(num->K)->B)(group_tuple_merge (G:K group) k t)`;
                   `\k. (y:(num->K)->B)(group_tuple_merge (G:K group) k t)`]
           ABELIAN_GROUP_SUM_SIGNED_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN
    ASM_SIMP_TAC[GROUP_SUM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `x:(num->K)->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_coboundary (G:K group) (M:B group#(A->B->B)) (act:K->B->B) n
      (RESTRICTION (group_tuples G n) (\t. SND M (a:A) ((x:(num->K)->B) t))) =
    group_coboundary G M act n (\t. SND M a (x t))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_COBOUNDARY_EQ THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[group_coboundary; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_TUPLES_SUC]) THEN
  SUBGOAL_THEN
   `!k. k <= n
        ==> (x:(num->K)->B)(group_tuple_merge (G:K group) k t) IN
            group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_TUPLE_MERGE_IN_GROUP_TUPLES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (FST M,FST M) (SND (M:B group#(A->B->B)) (a:A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`; `a:A`]
           GROUP_HOMOMORPHISM_MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
                 `n:num`; `SND (M:B group#(A->B->B)) (a:A)`;
                 `\k. (x:(num->K)->B)(group_tuple_merge (G:K group) k t)`]
         ABELIAN_GROUP_SUM_SIGNED_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[GROUP_SUM]);;

(* The double alternating sum over the merges of a tuple vanishes: the term  *)
(* (k,l) with k <= l cancels against the term (l + 1,k).                     *)
let GROUP_COBOUNDARY_DOUBLE_SUM = prove
 (`!G (H:B group) n (h:(num->K)->B) t.
        abelian_group H /\
        (!s. s IN group_tuples G n ==> h s IN group_carrier H) /\
        (!s s'. (!i. i < n ==> s i = s' i) ==> h s = h s') /\
        t IN group_tuples G (SUC(SUC n))
        ==> group_sum H (0..SUC n)
             (\k. if EVEN k
                  then group_inv H
                        (group_sum H (0..n)
                          (\l. if EVEN l
                               then group_inv H
                                     (h(group_tuple_merge G l
                                         (group_tuple_merge G k t)))
                               else h(group_tuple_merge G l
                                       (group_tuple_merge G k t))))
                  else group_sum H (0..n)
                          (\l. if EVEN l
                               then group_inv H
                                     (h(group_tuple_merge G l
                                         (group_tuple_merge G k t)))
                               else h(group_tuple_merge G l
                                       (group_tuple_merge G k t)))) =
            group_id H`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `w = \k l. if EVEN k
              then group_inv H
                    (if EVEN l
                     then group_inv H
                           (h(group_tuple_merge G l (group_tuple_merge G k t)))
                     else h(group_tuple_merge G l (group_tuple_merge G k t)))
              else if EVEN l
                   then group_inv H
                         (h(group_tuple_merge G l (group_tuple_merge G k t)))
                   else (h:(num->K)->B)(group_tuple_merge G l
                                        (group_tuple_merge G k t))` THEN
  SUBGOAL_THEN
   `!k l. k <= SUC n /\ l <= n
          ==> (h:(num->K)->B)
              (group_tuple_merge G l (group_tuple_merge G k t)) IN
              group_carrier H`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC GROUP_TUPLE_MERGE_IN_GROUP_TUPLES THEN
    MATCH_MP_TAC GROUP_TUPLE_MERGE_IN_GROUP_TUPLES THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k l. k <= SUC n /\ l <= n ==> (w:num->num->B) k l IN group_carrier H`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REPEAT STRIP_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum H (0..SUC n) (\k. group_sum H (0..n) ((w:num->num->B) k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    EXPAND_TAC "w" THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ABELIAN_GROUP_SUM_INV THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_SUM_PRODUCT o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `{i,j | i IN 0..SUC n /\ j IN 0..n} =
    {k,l | k IN 0..n /\ l IN k..n} UNION
    IMAGE (\(k,l). SUC l,k) {k,l | k IN 0..n /\ l IN k..n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_UNION; IN_IMAGE;
                EXISTS_PAIR_THM; IN_ELIM_PAIR_THM; IN_NUMSEG; LE_0] THEN
    REWRITE_TAC[PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`k:num`; `l:num`] THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_CASES_TAC `k:num <= l` THENL
       [DISJ1_TAC THEN ASM_ARITH_TAC;
        DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`l:num`; `k - 1:num`] THEN
        ASM_ARITH_TAC];
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `P = {k,l | k IN 0..n /\ l IN k..n}` THEN
  SUBGOAL_THEN `FINITE(P:num#num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    REWRITE_TAC[FINITE_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k l:num. (k,l) IN P <=> k <= l /\ l <= (n:num)`
    ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_PAIR_THM; IN_NUMSEG] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_UNION o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
     [REWRITE_TAC[DISJOINT; EXTENSION; NOT_IN_EMPTY; IN_INTER;
                  FORALL_PAIR_THM; IN_IMAGE; EXISTS_PAIR_THM] THEN
      ASM_REWRITE_TAC[PAIR_EQ] THEN ARITH_TAC;
      REWRITE_TAC[FORALL_PAIR_THM; IN_UNION; IN_IMAGE; EXISTS_PAIR_THM] THEN
      ASM_REWRITE_TAC[PAIR_EQ] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o rand o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM] THEN
    REWRITE_TAC[PAIR_EQ] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_MUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; FORALL_PAIR_THM; o_THM] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC GROUP_SUM_EQ_ID THEN
  REWRITE_TAC[FORALL_PAIR_THM; o_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `l:num`] THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:(num->K)->B)(group_tuple_merge G l (group_tuple_merge G k t)) IN
    group_carrier H /\
    (w:num->num->B) k l IN group_carrier H`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(w:num->num->B) (SUC l) k = group_inv H (w k l)`
  SUBST1_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[EVEN] THEN
    MP_TAC(ISPECL [`G:K group`; `n:num`; `h:(num->K)->B`; `t:num->K`;
                   `k:num`; `l:num`] GROUP_TUPLE_MERGE_MERGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `EVEN k` THEN ASM_CASES_TAC `EVEN l` THEN
    ASM_SIMP_TAC[GROUP_INV_INV; GROUP_INV];
    MATCH_MP_TAC GROUP_MUL_RINV THEN ASM_REWRITE_TAC[]]);;

let GROUP_COBOUNDARY_COBOUNDARY = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n f.
        group_module r G M act /\
        f IN group_carrier(FST(group_cochains G M n))
        ==> group_coboundary G M act (SUC n) (group_coboundary G M act n f) =
            group_id(FST(group_cochains G M (SUC(SUC n))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[GROUP_COCHAINS] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_COCHAINS]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [group_coboundary] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_TUPLES_SUC]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_TUPLES_SUC] o
    check (fun th -> rand(concl th) = `group_tuples (G:K group) (SUC n)`)) THEN
  ASM_SIMP_TAC[GROUP_COBOUNDARY_APPLY; GROUP_TUPLE_MERGE_IN_GROUP_TUPLES] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `SUC n`;
     `\k. (act:K->B->B) (group_tuple_merge (G:K group) k t 0)
            ((f:(num->K)->B) (group_tuple_merge G k t o SUC))`;
     `\k. group_sum (FST(M:B group#(A->B->B))) (0..n)
            (\l. if EVEN l
                 then group_inv (FST M)
                       ((f:(num->K)->B) (group_tuple_merge (G:K group) l
                                            (group_tuple_merge G k t)))
                 else f (group_tuple_merge G l (group_tuple_merge G k t)))`]
     ABELIAN_GROUP_SUM_SIGNED_MUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_SUM] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `SUC n`; `k:num`; `t:num->K`]
      GROUP_TUPLE_MERGE_IN_GROUP_TUPLES) THEN
    ASM_REWRITE_TAC[GROUP_TUPLES_SUC] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `FST(M:B group#(A->B->B))`; `n:num`;
                 `f:(num->K)->B`; `t:num->K`] GROUP_COBOUNDARY_DOUBLE_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_SUM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_THM; GSYM ONE]) THEN
  REWRITE_TAC[o_THM; GSYM ONE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_NUMSEG_SUC_LEFT o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[EVEN; GROUP_TUPLE_MERGE_SHIFT] THEN
    MATCH_MP_TAC GROUP_INV THEN
    ASM_SIMP_TAC[GROUP_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF; GROUP_TUPLE_MERGE_SHIFT; EVEN] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN
  SUBGOAL_THEN
   `group_homomorphism (FST(M:B group#(A->B->B)),FST M) ((act:K->B->B) (t 0))`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `group_module (r:A ring) (G:K group) (M:B group#(A->B->B))
                                (act:K->B->B)`) THEN
    REWRITE_TAC[group_module; module_homomorphism] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. (f:(num->K)->B)(group_tuple_merge (G:K group) k (\x. t (SUC x))) IN
        group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC GROUP_TUPLE_MERGE_IN_GROUP_TUPLES THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:K->B->B) (t 0) (act (t 1) ((f:(num->K)->B) (\x. t (SUC (SUC x))))) IN
    group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
                 `n:num`; `(act:K->B->B) (t 0)`;
                 `\k. (f:(num->K)->B)(group_tuple_merge (G:K group) k
                                      (\x. t (SUC x)))`]
         ABELIAN_GROUP_SUM_SIGNED_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `group_sum (FST M) (0..n)
     (\x. if ~EVEN x
          then group_inv (FST M)
                ((act:K->B->B) (t 0)
                  ((f:(num->K)->B)
                   (group_tuple_merge (G:K group) x (\x. t (SUC x)))))
          else act (t 0) (f (group_tuple_merge G x (\x. t (SUC x))))) =
    group_inv (FST(M:B group#(A->B->B)))
     (group_sum (FST M) (0..n)
      (\k. if EVEN k
           then group_inv (FST M)
                 (act (t 0) (f (group_tuple_merge G k (\x. t (SUC x)))))
           else act (t 0) (f (group_tuple_merge G k (\x. t (SUC x))))))`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_INV o
      rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV_INV];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_MUL_MUL_SWAP o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_SUM; GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_SUM; GROUP_MUL_LID; GROUP_ID]);;

let COCHAIN_COMPLEX_GROUP_COCHAINS = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> cochain_complex r (group_cochains G M,group_coboundary G M act)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cochain_complex] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_GROUP_COBOUNDARY] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[MODULE_GROUP_COCHAINS; group_module];
    ASM_MESON_TAC[GROUP_COBOUNDARY_COBOUNDARY]]);;

(* ------------------------------------------------------------------------- *)
(* Cocycles Z^n = ker d^n, coboundaries B^n = im d^(n-1) (B^0 = 0), and the  *)
(* cohomology group_cohomology G M act n = Z^n / B^n, a quotient module.     *)
(* They are the cocycles, the coboundaries and the cohomology of the complex *)
(* of cochains, so that their basic properties are those of                  *)
(* Algebra/cochain_complexes.ml: both are submodules of C^n, with B^n inside *)
(* Z^n, and the cohomology is a module. The cocycles and the group of the    *)
(* cohomology depend on M only through its group: the scalar multiplication  *)
(* can be replaced by any function.                                          *)
(* ------------------------------------------------------------------------- *)

let group_cocycles = new_definition
 `group_cocycles (G:K group) (M:B group#(A->B->B)) (act:K->B->B) n =
        group_kernel (FST(group_cochains G M n),
                      FST(group_cochains G M (SUC n)))
                     (group_coboundary G M act n)`;;

let IN_GROUP_COCYCLES = prove
 (`!(G:K group) (M:B group#(A->B->B)) (act:K->B->B) n c.
        c IN group_cocycles G M act n <=>
        c IN group_carrier(FST(group_cochains G M n)) /\
        group_coboundary G M act n c =
        group_id(FST(group_cochains G M (SUC n)))`,
  REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM]);;

let group_coboundaries = define
 `group_coboundaries (G:K group) (M:B group#(A->B->B)) (act:K->B->B) 0 =
        {group_id(FST(group_cochains G M 0))} /\
  group_coboundaries G M act (SUC n) =
        group_image (FST(group_cochains G M n),
                     FST(group_cochains G M (SUC n)))
                    (group_coboundary G M act n)`;;

let IN_GROUP_COBOUNDARIES = prove
 (`(!(G:K group) (M:B group#(A->B->B)) (act:K->B->B) c.
        c IN group_coboundaries G M act 0 <=>
        c = group_id(FST(group_cochains G M 0))) /\
   (!(G:K group) (M:B group#(A->B->B)) (act:K->B->B) n c.
        c IN group_coboundaries G M act (SUC n) <=>
        ?b. b IN group_carrier(FST(group_cochains G M n)) /\
            c = group_coboundary G M act n b)`,
  REWRITE_TAC[group_coboundaries; group_image; IN_SING; IN_IMAGE] THEN
  MESON_TAC[]);;

let group_cohomology = new_definition
 `group_cohomology (G:K group) (M:B group#(A->B->B)) (act:K->B->B) n =
        quotient_module
         (module_on (group_cochains G M n) (group_cocycles G M act n))
         (group_coboundaries G M act n)`;;

let COCHAIN_COCYCLES_GROUP_COCHAINS = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) n.
        cochain_cocycles (group_cochains G M,group_coboundary G M act) n =
        group_cocycles G M act n`,
  REWRITE_TAC[cochain_cocycles; group_cocycles]);;

let COCHAIN_COBOUNDARIES_GROUP_COCHAINS = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) n.
        cochain_coboundaries (group_cochains G M,group_coboundary G M act) n =
        group_coboundaries G M act n`,
  REPLICATE_TAC 3 GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[cochain_coboundaries; group_coboundaries]);;

let COCHAIN_COHOMOLOGY_GROUP_COCHAINS = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) n.
        cochain_cohomology (group_cochains G M,group_coboundary G M act) n =
        group_cohomology G M act n`,
  REWRITE_TAC[cochain_cohomology; group_cohomology; module_on;
              COCHAIN_COCYCLES_GROUP_COCHAINS;
              COCHAIN_COBOUNDARIES_GROUP_COCHAINS]);;

let SUBMODULE_GROUP_COCYCLES = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n.
        group_module r G M act
        ==> submodule r (group_cochains G M n) (group_cocycles G M act n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP COCHAIN_COMPLEX_GROUP_COCHAINS) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o MATCH_MP SUBMODULE_COCHAIN_COCYCLES) THEN
  REWRITE_TAC[COCHAIN_COCYCLES_GROUP_COCHAINS]);;

let SUBMODULE_GROUP_COBOUNDARIES = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n.
        group_module r G M act
        ==> submodule r (group_cochains G M n)
                        (group_coboundaries G M act n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP COCHAIN_COMPLEX_GROUP_COCHAINS) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o
    MATCH_MP SUBMODULE_COCHAIN_COBOUNDARIES) THEN
  REWRITE_TAC[COCHAIN_COBOUNDARIES_GROUP_COCHAINS]);;

let GROUP_COBOUNDARIES_SUBSET_COCYCLES = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n.
        group_module r G M act
        ==> group_coboundaries G M act n SUBSET group_cocycles G M act n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP COCHAIN_COMPLEX_GROUP_COCHAINS) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o
    MATCH_MP COCHAIN_COBOUNDARIES_SUBSET_COCYCLES) THEN
  REWRITE_TAC[COCHAIN_COCYCLES_GROUP_COCHAINS;
              COCHAIN_COBOUNDARIES_GROUP_COCHAINS]);;

let MODULE_GROUP_COHOMOLOGY = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n.
        group_module r G M act ==> module r (group_cohomology G M act n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP COCHAIN_COMPLEX_GROUP_COCHAINS) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o MATCH_MP MODULE_COCHAIN_COHOMOLOGY) THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_GROUP_COCHAINS]);;

let SUBGROUP_GROUP_COCYCLES = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n.
        group_module r G M act
        ==> group_cocycles G M act n subgroup_of FST(group_cochains G M n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP COCHAIN_COMPLEX_GROUP_COCHAINS) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o MATCH_MP SUBGROUP_COCHAIN_COCYCLES) THEN
  REWRITE_TAC[COCHAIN_COCYCLES_GROUP_COCHAINS]);;

let SUBMODULE_GROUP_COBOUNDARIES_COCYCLES = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n.
        group_module r G M act
        ==> module r (module_on (group_cochains G M n)
                                (group_cocycles G M act n)) /\
            submodule r (module_on (group_cochains G M n)
                                   (group_cocycles G M act n))
                      (group_coboundaries G M act n) /\
            group_coboundaries G M act n normal_subgroup_of
            subgroup_generated (FST(group_cochains G M n))
                               (group_cocycles G M act n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP COCHAIN_COMPLEX_GROUP_COCHAINS) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o
    MATCH_MP SUBMODULE_COCHAIN_COBOUNDARIES_COCYCLES) THEN
  REWRITE_TAC[module_on; COCHAIN_COCYCLES_GROUP_COCHAINS;
              COCHAIN_COBOUNDARIES_GROUP_COCHAINS]);;

let FINITE_GROUP_COHOMOLOGY = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n.
        group_module r G M act /\
        FINITE(group_carrier G) /\ FINITE(group_carrier(FST M))
        ==> FINITE(group_carrier(FST(group_cohomology G M act n)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_cohomology; module_on; quotient_module; FST] THEN
  MATCH_MP_TAC FINITE_QUOTIENT_GROUP THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `n:num`]
                SUBMODULE_GROUP_COBOUNDARIES_COCYCLES) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC FINITE_SUBGROUP_GENERATED THEN
  MATCH_MP_TAC FINITE_GROUP_COCHAINS THEN ASM_REWRITE_TAC[]);;

let GROUP_COCYCLES_ANY_SCALARS = prove
 (`!G (M:B group#(A->B->B)) (e:C->B->B) (act:K->B->B) n.
     group_cocycles G (FST M,e) act n = group_cocycles G M act n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_cocycles; group_cochains; module_on;
              FST_PRODUCT_MODULE] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; group_coboundary; FST]);;

let GROUP_COHOMOLOGY_ANY_SCALARS = prove
 (`!G (M:B group#(A->B->B)) (e:C->B->B) (act:K->B->B) n.
        FST(group_cohomology G (FST M,e) act n) =
        FST(group_cohomology G M act n)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(!n. FST(group_cochains (G:K group)
                            (FST(M:B group#(A->B->B)),e:C->B->B) n) =
         FST(group_cochains G M n)) /\
    (!n. group_coboundary G (FST M,e) (act:K->B->B) n =
         group_coboundary G M act n)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[group_cochains; module_on; product_module; FUN_EQ_THM;
                group_coboundary; FST];
    ALL_TAC] THEN
  REWRITE_TAC[group_cohomology; module_on; quotient_module; FST;
              group_cocycles] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_coboundaries]);;

(* ------------------------------------------------------------------------- *)
(* Cohomology classes. The class of a cochain c is its coset by B^n          *)
(* (group_cohomology_class; the coset is the same in C^n and in Z^n). The    *)
(* elements of group_cohomology G M act n are the classes of the cocycles,   *)
(* and the module H^n is computed on cocycles: the sum of two classes, the   *)
(* scalar multiples, the negative and the integer multiples of a class are   *)
(* the classes of those of the cocycles. Two cocycles have the same class    *)
(* iff they differ by a coboundary, and the zero of H^n is B^n. A cocycle    *)
(* lies in its class, and the element of a class that @ chooses is a cocycle *)
(* with that class. H^n is trivial exactly when every n-cocycle is a         *)
(* coboundary.                                                               *)
(* ------------------------------------------------------------------------- *)

let group_cohomology_class = new_definition
 `group_cohomology_class (G:K group) (M:B group#(A->B->B)) (act:K->B->B) n
                         (f:(num->K)->B) =
        right_coset (FST(group_cochains G M n))
                    (group_coboundaries G M act n) f`;;

let GROUP_COHOMOLOGY_CLASS_ALT = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) n f.
        group_cohomology_class G M act n f =
        right_coset (subgroup_generated (FST(group_cochains G M n))
                                        (group_cocycles G M act n))
                    (group_coboundaries G M act n) f`,
  REWRITE_TAC[group_cohomology_class; RIGHT_COSET_SUBGROUP_GENERATED]);;

let COCHAIN_COHOMOLOGY_CLASS_GROUP_COCHAINS = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) n c.
        cochain_cohomology_class
         (group_cochains G M,group_coboundary G M act) n c =
        group_cohomology_class G M act n c`,
  REWRITE_TAC[cochain_cohomology_class; group_cohomology_class;
              COCHAIN_COBOUNDARIES_GROUP_COCHAINS]);;

let CARRIER_GROUP_COHOMOLOGY = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n.
        group_module r G M act
        ==> group_carrier(FST(group_cohomology G M act n)) =
            {group_cohomology_class G M act n c |c|
             c IN group_cocycles G M act n}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP COCHAIN_COMPLEX_GROUP_COCHAINS) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o MATCH_MP CARRIER_COCHAIN_COHOMOLOGY) THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_GROUP_COCHAINS;
              COCHAIN_COHOMOLOGY_CLASS_GROUP_COCHAINS;
              COCHAIN_COCYCLES_GROUP_COCHAINS]);;

let GROUP_COHOMOLOGY_CLASS_CLAUSES = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n.
        group_module r G M act
        ==> (!c c'. c IN group_cocycles G M act n /\
                    c' IN group_cocycles G M act n
                    ==> group_mul (FST(group_cohomology G M act n))
                         (group_cohomology_class G M act n c)
                         (group_cohomology_class G M act n c') =
                        group_cohomology_class G M act n
                         (group_mul (FST(group_cochains G M n)) c c')) /\
            (!a c. a IN ring_carrier r /\ c IN group_cocycles G M act n
                   ==> SND(group_cohomology G M act n) a
                         (group_cohomology_class G M act n c) =
                       group_cohomology_class G M act n
                        (SND(group_cochains G M n) a c)) /\
            (!c c'. c IN group_cocycles G M act n /\
                    c' IN group_cocycles G M act n
                    ==> (group_cohomology_class G M act n c =
                         group_cohomology_class G M act n c' <=>
                         group_div (FST(group_cochains G M n)) c c' IN
                         group_coboundaries G M act n)) /\
            group_id(FST(group_cohomology G M act n)) =
            group_coboundaries G M act n /\
            (!c. c IN group_cocycles G M act n
                 ==> (group_cohomology_class G M act n c =
                      group_coboundaries G M act n <=>
                      c IN group_coboundaries G M act n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP COCHAIN_COMPLEX_GROUP_COCHAINS) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o
    MATCH_MP COCHAIN_COHOMOLOGY_CLASS_CLAUSES) THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_GROUP_COCHAINS;
              COCHAIN_COHOMOLOGY_CLASS_GROUP_COCHAINS;
              COCHAIN_COCYCLES_GROUP_COCHAINS;
              COCHAIN_COBOUNDARIES_GROUP_COCHAINS; group_div]);;

let GROUP_COHOMOLOGY_CLASS_SELF = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n c.
        group_module r G M act /\ c IN group_cocycles G M act n
        ==> c IN group_cohomology_class G M act n c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GROUP_COHOMOLOGY_CLASS_ALT] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[module_on] o SPEC `n:num` o
    MATCH_MP SUBMODULE_GROUP_COBOUNDARIES_COCYCLES) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `n:num` o
              MATCH_MP SUBGROUP_GROUP_COCYCLES) THEN
  MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]);;

let GROUP_COHOMOLOGY_REPRESENTATIVE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n x.
        group_module r G M act /\
        x IN group_carrier(FST(group_cohomology G M act n))
        ==> (@c. c IN x) IN group_cocycles G M act n /\
            (@c. c IN x) IN x /\
            group_cohomology_class G M act n (@c. c IN x) = x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP COCHAIN_COMPLEX_GROUP_COCHAINS) MP_TAC) THEN
  REWRITE_TAC[GSYM COCHAIN_COHOMOLOGY_GROUP_COCHAINS] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(group_cochains G (M:B group#(A->B->B)),
      group_coboundary G M (act:K->B->B))`;
    `n:num`; `x:((num->K)->B)->bool`] COCHAIN_COHOMOLOGY_REPRESENTATIVE) THEN
  ASM_REWRITE_TAC[COCHAIN_COCYCLES_GROUP_COCHAINS;
                  COCHAIN_COHOMOLOGY_CLASS_GROUP_COCHAINS]);;

let GROUP_COHOMOLOGY_CLASS_INV = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n c.
        group_module r G M act /\ c IN group_cocycles G M act n
        ==> group_inv (FST(group_cohomology G M act n))
             (group_cohomology_class G M act n c) =
            group_cohomology_class G M act n
             (group_inv (FST(group_cochains G M n)) c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `n:num` o
              MATCH_MP SUBGROUP_GROUP_COCYCLES) THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o
    MATCH_MP MODULE_EPIMORPHISM_COCHAIN_COHOMOLOGY_CLASS o
    MATCH_MP COCHAIN_COMPLEX_GROUP_COCHAINS) THEN
  DISCH_THEN(MP_TAC o SPEC `c:(num->K)->B` o
    MATCH_MP GROUP_HOMOMORPHISM_INV o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    MATCH_MP MODULE_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[FST; MODULE_ON; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED;
               COCHAIN_COCYCLES_GROUP_COCHAINS;
               COCHAIN_COHOMOLOGY_GROUP_COCHAINS;
               COCHAIN_COHOMOLOGY_CLASS_GROUP_COCHAINS]);;

let GROUP_COHOMOLOGY_CLASS_POW = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n c k.
        group_module r G M act /\ c IN group_cocycles G M act n
        ==> group_pow (FST(group_cochains G M n)) c k IN
            group_cocycles G M act n /\
            group_pow (FST(group_cohomology G M act n))
             (group_cohomology_class G M act n c) k =
            group_cohomology_class G M act n
             (group_pow (FST(group_cochains G M n)) c k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `n:num` o
              MATCH_MP SUBGROUP_GROUP_COCYCLES) THEN
  ASM_SIMP_TAC[IN_SUBGROUP_POW] THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o
    MATCH_MP MODULE_EPIMORPHISM_COCHAIN_COHOMOLOGY_CLASS o
    MATCH_MP COCHAIN_COMPLEX_GROUP_COCHAINS) THEN
  DISCH_THEN(MP_TAC o SPECL [`c:(num->K)->B`; `k:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    MATCH_MP MODULE_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[FST; MODULE_ON; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_POW_SUBGROUP_GENERATED;
               COCHAIN_COCYCLES_GROUP_COCHAINS;
               COCHAIN_COHOMOLOGY_GROUP_COCHAINS;
               COCHAIN_COHOMOLOGY_CLASS_GROUP_COCHAINS]);;

let TRIVIAL_GROUP_COHOMOLOGY = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n.
        group_module r G M act
        ==> (trivial_group(FST(group_cohomology G M act n)) <=>
             group_cocycles G M act n SUBSET group_coboundaries G M act n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TRIVIAL_GROUP_SUBSET] THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o
              MATCH_MP GROUP_COHOMOLOGY_CLASS_CLAUSES) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  FIRST_ASSUM(SUBST1_TAC o SPEC `n:num` o
              MATCH_MP CARRIER_GROUP_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_SING] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Degree 0: H^0(G,M) = M^G. The 0-tuples are all of num->K, so a 0-cochain  *)
(* is a constant function, and (d c)(g) = g x - x for c = \t. x; the         *)
(* 0-cocycles are the constants with invariant values. Since B^0 = 0, each   *)
(* class of H^0 is the singleton {\t. x} of a constant cocycle with x in     *)
(* M^G, with the operations of M on the values; there is an isomorphism from *)
(* H^0 onto the module on the submodule M^G of M that takes the class of     *)
(* \t. x to x, and taking the class is an isomorphism from the module on the *)
(* 0-cocycles onto H^0. For the module of homomorphisms of two G-modules,    *)
(* with the action hom_module_action, the invariants are the homomorphisms   *)
(* of G-modules, which gives its H^0.                                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_COCHAINS_0 = prove
 (`!G (M:B group#(A->B->B)) c.
        c IN group_carrier(FST(group_cochains (G:K group) M 0)) <=>
        ?x. x IN group_carrier(FST M) /\ c = \t. x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  REWRITE_TAC[GROUP_TUPLES_0; IN_UNIV; CONJUNCT1 LT; IN_EXTENSIONAL] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `(c:(num->K)->B) ARB` THEN
    ASM_REWRITE_TAC[FUN_EQ_THM];
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let GROUP_COBOUNDARY_0_CONST = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) x.
        x IN group_carrier(FST M)
        ==> group_coboundary G M act 0 (\t. x) =
            RESTRICTION (group_tuples G 1)
             (\t. group_div (FST M) (act (t 0) x) x)`,
  PURE_REWRITE_TAC[group_div] THEN
  SIMP_TAC[group_coboundary; GSYM ONE; NUMSEG_SING; GROUP_SUM_SING; EVEN;
           GROUP_INV]);;

let GROUP_COCYCLES_0 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) c.
        group_module r G M act
        ==> (c IN group_cocycles G M act 0 <=>
             ?x. x IN group_invariants G M act /\ c = \t. x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN
  REWRITE_TAC[GROUP_COCHAINS] THEN
  REWRITE_TAC[group_coboundary; RESTRICTION_EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; GROUP_TUPLES_0; IN_UNIV; CONJUNCT1 LT;
              group_invariants; EXTENSIONAL; NUMSEG_SING; GROUP_SUM_SING;
              EVEN] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN ABBREV_TAC `x = (c:(num->K)->B) ARB` THEN
    SUBGOAL_THEN `c = \t:num->K. (x:B)` SUBST_ALL_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN EXPAND_TAC "x" THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    RULE_ASSUM_TAC BETA_RULE THEN EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(\i:num. g:K)`) THEN
    ASM_SIMP_TAC[IN_GROUP_TUPLES; GROUP_INV;
                 REWRITE_RULE[group_div] GROUP_DIV_EQ_ID];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:num->K` THEN REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:num->K) 0 IN group_carrier G` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV]]);;

let GROUP_COHOMOLOGY_0 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> ?f. module_isomorphism r
                 (group_cohomology G M act 0,
                  module_on M (group_invariants G M act)) f /\
                !x. x IN group_invariants G M act
                    ==> f(group_cohomology_class G M act 0 (\t. x)) = x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_ALL o MATCH_MP GROUP_COCYCLES_0) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o SPEC `0` o
    MATCH_MP SUBMODULE_GROUP_COBOUNDARIES_COCYCLES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_MODULE_ON_SUBMODULE o
    SPEC `0` o MATCH_MP SUBMODULE_GROUP_COCYCLES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_MODULE_ON_SUBMODULE o
    MATCH_MP SUBMODULE_GROUP_INVARIANTS) THEN
  SUBGOAL_THEN
   `module_isomorphism r
     (module_on (group_cochains G (M:B group#(A->B->B)) 0)
                (group_cocycles G M (act:K->B->B) 0),
      module_on M (group_invariants G M act))
     (\c:(num->K)->B. c ARB)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_KERNEL_IMAGE THEN
    ASM_REWRITE_TAC[MODULE_ON; CONJUNCT2 SUBGROUP_GENERATED] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN
      SIMP_TAC[MODULE_HOMOMORPHISM_FROM_SUBMODULE;
               MODULE_HOMOMORPHISM_GROUP_COCHAINS_EVAL; GROUP_TUPLES_0;
               IN_UNIV] THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; LEFT_IMP_EXISTS_THM] THEN
      SIMP_TAC[];
      REWRITE_TAC[GROUP_COCHAINS; GROUP_TUPLES_0; RESTRICTION_UNIV;
                  IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
      SIMP_TAC[];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN EXISTS_TAC `\t:num->K. (y:B)` THEN
      REWRITE_TAC[] THEN EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP MODULE_ISOMORPHISM_COCHAIN_COHOMOLOGY_CLASS_0 o
    MATCH_MP COCHAIN_COMPLEX_GROUP_COCHAINS) THEN
  REWRITE_TAC[FST; COCHAIN_COCYCLES_GROUP_COCHAINS;
              COCHAIN_COHOMOLOGY_GROUP_COCHAINS] THEN
  GEN_REWRITE_TAC LAND_CONV [module_isomorphism] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; MODULE_ISOMORPHISMS_ISOMORPHISM] THEN
  ASM_REWRITE_TAC[COCHAIN_COHOMOLOGY_CLASS_GROUP_COCHAINS] THEN
  GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `(\c:(num->K)->B. c ARB) o
    (g:(((num->K)->B)->bool)->(num->K)->B)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `module_on (group_cochains G (M:B group#(A->B->B)) 0)
                (group_cocycles G M (act:K->B->B) 0)` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN
     `(g:(((num->K)->B)->bool)->(num->K)->B)
      (group_cohomology_class G (M:B group#(A->B->B)) (act:K->B->B) 0
        (\t. x)) = (\t. x)`
     (fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `x:B` THEN
    ASM_REWRITE_TAC[]]);;

let MODULE_ISOMORPHISM_GROUP_COHOMOLOGY_CLASS_0 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> module_isomorphism r
             (module_on (group_cochains G M 0) (group_cocycles G M act 0),
              group_cohomology G M act 0)
             (group_cohomology_class G M act 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP COCHAIN_COMPLEX_GROUP_COCHAINS) THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP MODULE_ISOMORPHISM_COCHAIN_COHOMOLOGY_CLASS_0) THEN
  REWRITE_TAC[FST; COCHAIN_COCYCLES_GROUP_COCHAINS;
              COCHAIN_COHOMOLOGY_GROUP_COCHAINS] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; COCHAIN_COHOMOLOGY_CLASS_GROUP_COCHAINS]);;

let GROUP_COHOMOLOGY_0_EXPLICIT = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> group_carrier(FST(group_cohomology G M act 0)) =
            {{\t:num->K. x} | x IN group_invariants G M act} /\
            (!x y. group_mul (FST(group_cohomology G M act 0))
                    {\t:num->K. x} {\t. y} =
                   {\t. group_mul (FST M) x y}) /\
            (!a x. a IN ring_carrier r /\ x IN group_invariants G M act
                   ==> SND(group_cohomology G M act 0) a {\t:num->K. x} =
                       {\t. SND M a x})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CARRIER_COCHAIN_COHOMOLOGY_0 o
    MATCH_MP COCHAIN_COMPLEX_GROUP_COCHAINS) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o SPEC `0` o
    MATCH_MP SUBMODULE_GROUP_COBOUNDARIES_COCYCLES) THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_GROUP_COCHAINS;
              COCHAIN_COCYCLES_GROUP_COCHAINS] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_COCYCLES_0 th]) THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[group_cohomology; QUOTIENT_MODULE; MODULE_ON] THEN
  REWRITE_TAC[group_coboundaries; IMAGE_CLAUSES; GROUP_SETMUL_SING;
              CONJUNCT2 SUBGROUP_GENERATED; GROUP_COCHAINS; GROUP_TUPLES_0;
              RESTRICTION_UNIV; IN_GROUP_INVARIANTS] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[];
    FIRST_ASSUM(fun th -> SIMP_TAC[GROUP_MUL_LID;
      MATCH_MP MODULE_SMUL_GEN (MATCH_MP GROUP_MODULE_IMP_MODULE th)])]);;

let GROUP_COHOMOLOGY_0_CLASS = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) x.
        group_module r G M act /\ x IN group_invariants G M act
        ==> group_cohomology_class G M act 0 (\t:num->K. x) = {\t. x}`,
  REWRITE_TAC[IN_GROUP_INVARIANTS] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM COCHAIN_COHOMOLOGY_CLASS_GROUP_COCHAINS] THEN
  MATCH_MP_TAC COCHAIN_COHOMOLOGY_0_CLASS THEN
  REWRITE_TAC[FST; GROUP_COCHAINS_0] THEN EXISTS_TAC `x:B` THEN
  ASM_REWRITE_TAC[]);;

let GROUP_INVARIANTS_HOM_MODULE_COHOMOLOGY_0 = prove
 (`!r G (V:C group#(A->C->C)) (actV:K->C->C) (X:B group#(A->B->B))
   (actX:K->B->B).
        group_module r G V actV /\ group_module r G X actX
        ==> group_invariants G (hom_module r (V,X))
              (hom_module_action G V actV actX) =
            {f | f IN EXTENSIONAL (group_carrier(FST V)) /\
                 group_module_homomorphism r G (V,X) (actV,actX) f} /\
            group_carrier(FST(group_cohomology G (hom_module r (V,X))
                                (hom_module_action G V actV actX) 0)) =
            {{\t:num->K. f} | f IN EXTENSIONAL (group_carrier(FST V)) /\
                              group_module_homomorphism r G (V,X)
                                (actV,actX) f}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module r (V:C group#(A->C->C)) /\ module r (X:B group#(A->B->B))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_invariants G (hom_module r ((V:C group#(A->C->C)),
                                      (X:B group#(A->B->B))))
      (hom_module_action G V (actV:K->C->C) (actX:K->B->B)) =
    {f | f IN EXTENSIONAL (group_carrier(FST V)) /\
         group_module_homomorphism r G (V,X) (actV,actX) f}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `V:C group#(A->C->C)`; `X:B group#(A->B->B)`]
      HOM_MODULE_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[group_invariants; EXTENSION; IN_ELIM_THM;
                    group_module_homomorphism] THEN
    X_GEN_TAC `f:C->B` THEN
    ASM_CASES_TAC `(f:C->B) IN EXTENSIONAL (group_carrier(FST(V:C
      group#(A->C->C))))`
    THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `module_homomorphism r ((V:C group#(A->C->C)),(X:B
      group#(A->B->B))) (f:C->B)`
    THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> rand(concl th) = `f:C->B`)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
      check (fun th -> rand(concl th) = `actV:K->C->C`)) THEN
    ASSUME_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] GROUP_MODULE_ACTION_INV)
      (ASSUME `group_module r G (V:C group#(A->C->C)) (actV:K->C->C)`)) THEN
    ASSUME_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] GROUP_MODULE_ACTION_INV)
      (ASSUME `group_module r G (X:B group#(A->B->B)) (actX:K->B->B)`)) THEN
    REWRITE_TAC[hom_module_action] THEN EQ_TAC THENL
     [DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`g:K`; `x:C`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `(actV:K->C->C) g x` o
        C MP (ASSUME `(g:K) IN group_carrier G`) o SPEC `g:K`) THEN
      ASM_SIMP_TAC[RESTRICTION];
      DISCH_TAC THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN
      EXISTS_TAC `group_carrier(FST(V:C group#(A->C->C)))` THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      MP_TAC(ISPECL [`g:K`; `(actV:K->C->C) (group_inv G g) x`]
        (ASSUME `!g x. g IN group_carrier G /\
                       x IN group_carrier(FST(V:C group#(A->C->C)))
                       ==> (f:C->B)((actV:K->C->C) g x) =
                           (actX:K->B->B) g (f x)`)) THEN
      ASM_SIMP_TAC[GROUP_INV]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `hom_module r ((V:C group#(A->C->C)),(X:B group#(A->B->B)))`;
                 `hom_module_action G (V:C group#(A->C->C)) (actV:K->C->C)
                    (actX:K->B->B)`]
    GROUP_COHOMOLOGY_0_EXPLICIT) THEN
  ASM_SIMP_TAC[GROUP_MODULE_HOM_MODULE] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Crossed homomorphisms (also called derivations).                          *)
(* crossed_homomorphisms G M act is the set of the functions f from G to M   *)
(* with f(g h) = f(g) + g f(h), a submodule of the module                    *)
(* product_module (group_carrier G) (\g. M) of the functions from G to M.    *)
(* The principal ones, g |-> g x - x, are the image of a module homomorphism *)
(* from M (principal_crossed_homomorphisms). Crossed homomorphisms depend on *)
(* the action only through its values on G and M, and they pull back along a *)
(* homomorphism of groups. For a subgroup s of M, those into module_on M s   *)
(* are those into M with values in s, and the principal ones are those of    *)
(* the elements of s. For the trivial action the crossed homomorphisms are   *)
(* the group homomorphisms and the only principal one is 0. For an           *)
(* epimorphism q from G onto G', with G acting through q, a crossed          *)
(* homomorphism that vanishes on the kernel of q descends to G', and the     *)
(* principal ones pull back along q.                                         *)
(* ------------------------------------------------------------------------- *)

let crossed_homomorphisms = new_definition
 `crossed_homomorphisms (G:K group) (M:B group#(A->B->B)) (act:K->B->B) =
        {f | f IN EXTENSIONAL (group_carrier G) /\
             (!g. g IN group_carrier G ==> f g IN group_carrier(FST M)) /\
             !g h. g IN group_carrier G /\ h IN group_carrier G
                   ==> f(group_mul G g h) =
                       group_mul (FST M) (f g) (act g (f h))}`;;

let IN_CROSSED_HOMOMORPHISMS = prove
 (`!(G:K group) (M:B group#(A->B->B)) (act:K->B->B) f.
        f IN crossed_homomorphisms G M act <=>
        f IN EXTENSIONAL (group_carrier G) /\
        (!g. g IN group_carrier G ==> f g IN group_carrier(FST M)) /\
        (!g h. g IN group_carrier G /\ h IN group_carrier G
               ==> f(group_mul G g h) =
                   group_mul (FST M) (f g) (act g (f h)))`,
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM]);;

let principal_crossed_homomorphisms = new_definition
 `principal_crossed_homomorphisms (G:K group) (M:B group#(A->B->B))
                                  (act:K->B->B) =
        IMAGE (\x. RESTRICTION (group_carrier G)
                    (\g. group_div (FST M) (act g x) x))
              (group_carrier(FST M))`;;

let IN_PRINCIPAL_CROSSED_HOMOMORPHISMS = prove
 (`!(G:K group) (M:B group#(A->B->B)) (act:K->B->B) f.
        f IN principal_crossed_homomorphisms G M act <=>
        ?x. x IN group_carrier(FST M) /\
            f = RESTRICTION (group_carrier G)
                 (\g. group_div (FST M) (act g x) x)`,
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
  MESON_TAC[]);;

let SUBMODULE_CROSSED_HOMOMORPHISMS = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> submodule r (product_module (group_carrier G) (\g:K. M))
                        (crossed_homomorphisms G M act)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `H:B group`; `e:A->B->B`; `act:K->B->B`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
              MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[product_module; submodule; subgroup_of; PRODUCT_GROUP; SUBSET;
              crossed_homomorphisms; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
              FST; SND] THEN
  REWRITE_TAC[MESON[IN] `!s (f:K->B). EXTENSIONAL s f <=> f IN EXTENSIONAL s`;
              RESTRICTION_IN_EXTENSIONAL] THEN
  SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  MODULE_NORM_TAC[GROUP_INV_MUL]);;

let CROSSED_HOMOMORPHISM_ID = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) f.
        group_module r G M act /\ f IN crossed_homomorphisms G M act
        ==> f(group_id G) = group_id(FST M)`,
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`group_id G:K`; `group_id G:K`] o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `group_mul (G:K group)`)) (concl th) &&
      can (find_term ((=) `f:K->B`)) (concl th))) THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_RID_UNIQUE THEN EXISTS_TAC `(f:K->B) (group_id G)` THEN
  ASM_SIMP_TAC[GROUP_ID]);;

let CROSSED_HOMOMORPHISMS_ACTION_EQ = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) act'.
        (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
               ==> act g x = act' g x)
        ==> crossed_homomorphisms G M act = crossed_homomorphisms G M act'`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[crossed_homomorphisms; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `f:K->B` THEN
  ASM_CASES_TAC
   `!g:K. g IN group_carrier G
          ==> (f:K->B) g IN group_carrier(FST(M:B group#(A->B->B)))` THEN
  ASM_SIMP_TAC[]);;

let CROSSED_HOMOMORPHISMS_PULLBACK = prove
 (`!G (Gv:E group) (M:B group#(A->B->B)) (act:H->B->B) (iv:E->H) c.
        group_homomorphism(Gv,G) iv /\ c IN crossed_homomorphisms G M act
        ==> RESTRICTION (group_carrier Gv) (\g. c (iv g)) IN
            crossed_homomorphisms Gv M (\g. act (iv g))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_homomorphism; crossed_homomorphisms; IN_ELIM_THM;
              SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL]);;

let CROSSED_HOMOMORPHISMS_MODULE_ON = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) s f.
        s subgroup_of FST M
        ==> (f IN crossed_homomorphisms G (module_on M s) act <=>
             f IN crossed_homomorphisms G M act /\
             !g. g IN group_carrier G ==> f g IN s)`,
  PURE_REWRITE_TAC[module_on] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_SIMP_TAC[crossed_homomorphisms; IN_ELIM_THM; FST;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[SUBGROUP_GENERATED] THEN ASM SET_TAC[]);;

let PRINCIPAL_CROSSED_HOMOMORPHISMS_MODULE_ON = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) s.
        s subgroup_of FST M
        ==> principal_crossed_homomorphisms G (module_on M s) act =
            IMAGE (\x. RESTRICTION (group_carrier G)
                        (\g. group_div (FST M) (act g x) x)) s /\
            principal_crossed_homomorphisms G (module_on M s) act SUBSET
            principal_crossed_homomorphisms G M act`,
  PURE_REWRITE_TAC[module_on; group_div] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_SIMP_TAC[principal_crossed_homomorphisms; group_div; FST;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[SUBGROUP_GENERATED] THEN
  MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[]);;

let CROSSED_HOMOMORPHISMS_TRIVIAL = prove
 (`!G (M:B group#(A->B->B)).
        crossed_homomorphisms G M (\g x. x) =
        {f | f IN EXTENSIONAL (group_carrier G) /\
             group_homomorphism (G,FST M) (f:K->B)}`,
  REWRITE_TAC[crossed_homomorphisms; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE]);;

let PRINCIPAL_CROSSED_HOMOMORPHISMS_TRIVIAL = prove
 (`!G (M:B group#(A->B->B)).
        principal_crossed_homomorphisms G M (\g x. x) =
        {RESTRICTION (group_carrier G) (\g:K. group_id(FST M))}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[principal_crossed_homomorphisms;
                                  group_div] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_SING] THEN GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV];
    DISCH_TAC THEN EXISTS_TAC `group_id(FST(M:B group#(A->B->B)))` THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID]]);;

let CROSSED_HOMOMORPHISMS_DESCENT = prove
 (`!(R:A ring) G G' (M:B group#(A->B->B)) (act:K->B->B) (act':L->B->B)
    (q:K->L) f.
        group_module R G M act /\ group_epimorphism (G,G') q /\
        (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
               ==> act g x = act' (q g) x) /\
        f IN crossed_homomorphisms G M act /\
        (!g. g IN group_carrier G /\ q g = group_id G'
             ==> f g = group_id(FST M))
        ==> RESTRICTION (group_carrier G')
              (\h. f(@g. g IN group_carrier G /\ q g = h)) IN
            crossed_homomorphisms G' M act' /\
            !g. g IN group_carrier G
                ==> f g = RESTRICTION (group_carrier G')
                           (\h. f(@g. g IN group_carrier G /\ q g = h)) (q g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> concl th = `group_homomorphism(G,G') (q:K->L)`)) THEN
  SUBGOAL_THEN `!g. g IN group_carrier G ==> (q:K->L) g IN group_carrier G'`
  ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (q:K->L) (group_carrier G) SUBSET group_carrier G'` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(f:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B))
    (act:K->B->B)` THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `!g x. g IN group_carrier G /\ x IN group_carrier(FST(M:B group#(A->B->B)))
          ==> (act:K->B->B) g x = (act':L->B->B) ((q:K->L) g) x` THEN
  SUBGOAL_THEN
   `!g1 g2. g1 IN group_carrier G /\ g2 IN group_carrier G /\
            (q:K->L) g1 = q g2
            ==> (f:K->B) g1 = f g2`
  (LABEL_TAC "inv") THENL
   [REPEAT STRIP_TAC THEN
    ABBREV_TAC `n = group_mul G (group_inv G g1) (g2:K)` THEN
    SUBGOAL_THEN `(n:K) IN group_carrier G` ASSUME_TAC THENL
     [EXPAND_TAC "n" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:K->B) n = group_id(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "n" THEN ASM_SIMP_TAC[GROUP_INV] THEN
      MATCH_MP_TAC GROUP_MUL_LINV THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `g2 = group_mul G g1 (n:K)` SUBST1_TAC THENL
     [EXPAND_TAC "n" THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier G'
        ==> (@g. g IN group_carrier G /\ (q:K->L) g = h) IN group_carrier G /\
            q(@g. g IN group_carrier G /\ q g = h) = h`
  (LABEL_TAC "sec") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
    UNDISCH_TAC `IMAGE (q:K->L) (group_carrier G) = group_carrier G'` THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`h1:L`; `h2:L`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
    ABBREV_TAC `g1 = @g. g IN group_carrier G /\ (q:K->L) g = h1` THEN
    ABBREV_TAC `g2 = @g. g IN group_carrier G /\ (q:K->L) g = h2` THEN
    SUBGOAL_THEN
     `g1 IN group_carrier G /\ (q:K->L) g1 = h1 /\
      g2 IN group_carrier G /\ q g2 = h2`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(f:K->B) (group_mul G g1 g2)` THEN CONJ_TAC THENL
     [USE_THEN "inv" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
      ASM_SIMP_TAC[]];
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    USE_THEN "inv" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

let PRINCIPAL_CROSSED_HOMOMORPHISMS_PULLBACK = prove
 (`!G G' (M:B group#(A->B->B)) (act:K->B->B) (act':L->B->B) (q:K->L) f f'.
        IMAGE q (group_carrier G) SUBSET group_carrier G' /\
        (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
               ==> act g x = act' (q g) x) /\
        f IN EXTENSIONAL (group_carrier G) /\
        (!g. g IN group_carrier G ==> f g = f'(q g)) /\
        f' IN principal_crossed_homomorphisms G' M act'
        ==> f IN principal_crossed_homomorphisms G M act`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[principal_crossed_homomorphisms; group_div; IN_IMAGE; SUBSET;
              FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `g:K` THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION];
    ASM_SMT_TAC[IN_EXTENSIONAL]]);;

let MODULE_HOMOMORPHISM_PRINCIPAL_CROSSED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> module_homomorphism r
             (M,product_module (group_carrier G) (\g:K. M))
             (\x. RESTRICTION (group_carrier G)
                   (\g. group_div (FST M) (act g x) x))`,
  PURE_REWRITE_TAC[group_div] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `H:B group`; `e:A->B->B`; `act:K->B->B`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
              MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; product_module; PRODUCT_GROUP; FST; SND;
              IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION] THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN MODULE_NORM_TAC[GROUP_INV_MUL]);;

let SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> submodule r (product_module (group_carrier G) (\g:K. M))
                        (principal_crossed_homomorphisms G M act)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[group_div] o
    MATCH_MP MODULE_HOMOMORPHISM_PRINCIPAL_CROSSED) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `FST(product_module (group_carrier (G:K group))
         (\g:K. M:B group#(A->B->B)))`;
    `SND(product_module (group_carrier (G:K group))
         (\g:K. M:B group#(A->B->B)))`;
    `\x. RESTRICTION (group_carrier (G:K group))
          (\g. group_mul (FST(M:B group#(A->B->B))) ((act:K->B->B) g x)
                          (group_inv (FST M) x))`]
   SUBMODULE_GROUP_IMAGE) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  REWRITE_TAC[group_image; principal_crossed_homomorphisms; group_div]);;

(* ------------------------------------------------------------------------- *)
(* Degree 1: H^1(G,M) is the module of crossed homomorphisms modulo the      *)
(* principal ones. A 1-cochain c is determined by the function               *)
(* g |-> c(\i. g); it is a cocycle iff that function is a                    *)
(* crossed homomorphism, so that it vanishes at the identity, and a          *)
(* coboundary iff it is principal; two 1-cochains c and c' differ by a       *)
(* coboundary iff c(g) = c'(g) + g x - x for some x in M. There is an        *)
(* isomorphism from H^1 that takes the class of a cocycle c to the class of  *)
(* g |-> c(\i. g); for the trivial action H^1(G,M) is the module of the      *)
(* homomorphisms from G to M. So H^1 is trivial exactly when every crossed   *)
(* homomorphism is principal.                                                *)
(* ------------------------------------------------------------------------- *)

let GROUP_COCHAINS_1_EQ = prove
 (`!G (M:B group#(A->B->B)) c c'.
        c IN group_carrier(FST(group_cochains G M 1)) /\
        c' IN group_carrier(FST(group_cochains G M 1)) /\
        (!g:K. g IN group_carrier G ==> c(\i:num. g) = c'(\i. g))
        ==> c = c'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  REWRITE_TAC[IN_EXTENSIONAL] THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `t:num->K` THEN
  ASM_CASES_TAC `(t:num->K) IN group_tuples G 1` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(t:num->K) 0 IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(t:num->K) IN group_tuples G 1` THEN
    REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:(num->K)->B) t = c (\i. t 0) /\ (c':(num->K)->B) t = c' (\i. t 0)`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`] THEN SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

let GROUP_COCHAINS_1_POINT = prove
 (`!G (M:B group#(A->B->B)) c.
        c IN group_carrier(FST(group_cochains G M 1))
        ==> !t:num->K. c t = c(\i:num. t 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  STRIP_TAC THEN X_GEN_TAC `t:num->K` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[ARITH_RULE `(i:num) < 1 <=> i = 0`] THEN SIMP_TAC[]);;

let GROUP_COCHAINS_1_VALUE = prove
 (`!G (M:B group#(A->B->B)) c.
        c IN group_carrier(FST(group_cochains G M 1))
        ==> !g:K. g IN group_carrier G
                  ==> c(\i:num. g) IN group_carrier(FST M)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COCHAINS_VALUE THEN
  MAP_EVERY EXISTS_TAC [`G:K group`; `1`] THEN
  ASM_REWRITE_TAC[IN_GROUP_TUPLES]);;

let MODULE_HOMOMORPHISM_GROUP_COCHAINS_1 = prove
 (`!r G (M:B group#(A->B->B)).
        module_homomorphism r
         (group_cochains G M 1,product_module (group_carrier G) (\g:K. M))
         (\c. RESTRICTION (group_carrier G) (\g. c(\i:num. g)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  REWRITE_TAC[GROUP_COCHAINS] THEN
  REWRITE_TAC[product_module; PRODUCT_GROUP; IN_ELIM_THM; FST; SND;
              IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION] THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  SIMP_TAC[RESTRICTION; IN_GROUP_TUPLES]);;

let GROUP_COCYCLES_1 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) c.
        group_module r G M act
        ==> (c IN group_cocycles G M act 1 <=>
             c IN group_carrier(FST(group_cochains G M 1)) /\
             RESTRICTION (group_carrier G) (\g. c(\i:num. g)) IN
             crossed_homomorphisms G M act)`,
  let lemma = prove
   (`!G a b c:A.
          abelian_group G /\
          a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G
          ==> (group_mul G a (group_mul G (group_inv G b) c) = group_id G <=>
               b = group_mul G c a)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul G a (group_mul G (group_inv G b) c) =
      group_mul G (group_mul G c a) (group_inv G b):A`
    SUBST1_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ABELIAN_GROUP_MUL_AC]) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ASM_SIMP_TAC[REWRITE_RULE[group_div] GROUP_DIV_EQ_ID; GROUP_MUL] THEN
      MESON_TAC[]]) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `c IN group_carrier(FST(group_cochains (G:K group)
                                (M:B group#(A->B->B)) 1))` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GROUP_COCHAINS] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_COCHAINS]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN
   `!t:num->K. t IN group_tuples G (SUC 1)
        ==> t 0 IN group_carrier G /\ t 1 IN group_carrier G /\
            (c:(num->K)->B)(t o SUC) = c(\i. t 1) /\
            c(group_tuple_merge G 0 t) = c(\i. group_mul G (t 0) (t 1)) /\
            c(group_tuple_merge G 1 t) = c(\i. t 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:num->K` THEN REWRITE_TAC[IN_GROUP_TUPLES] THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`; FORALL_UNWIND_THM2] THEN
    REWRITE_TAC[o_THM; ONE; GROUP_TUPLE_MERGE_SHIFT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:K. g IN group_carrier G
          ==> (c:(num->K)->B)(\i. g) IN
              group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_GROUP_TUPLES];
    ALL_TAC] THEN
  REWRITE_TAC[group_coboundary; RESTRICTION_EXTENSION; crossed_homomorphisms;
              IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
  SUBGOAL_THEN
   `!x:num->K. x IN group_tuples G (SUC 1)
      ==> (group_mul (FST M) (act (x 0) ((c:(num->K)->B) (\i. x 1)))
            (group_sum (FST(M:B group#(A->B->B))) (0..1)
              (\k. if EVEN k
                   then group_inv (FST M) (c (group_tuple_merge G k x))
                   else c (group_tuple_merge G k x))) = group_id (FST M) <=>
           c (\i. group_mul G (x 0) (x 1)) =
           group_mul (FST M) (c (\i. x 0)) (act (x 0) (c (\i. x 1))))`
   (fun th -> SIMP_TAC[th]) THENL
   [X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(c:(num->K)->B)(\i. x 0) IN group_carrier(FST(M:B group#(A->B->B))) /\
      c(\i. x 1) IN group_carrier(FST M) /\
      c(\i. group_mul (G:K group) (x 0) (x 1)) IN group_carrier(FST M)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_SUM_NUMSEG_1; ARITH; GROUP_INV] THEN
    MATCH_MP_TAC lemma THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:K`; `h:K`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\i:num. if i = 0 then g else h:K`) THEN
    REWRITE_TAC[IN_GROUP_TUPLES; ARITH_RULE `~(1 = 0)`] THEN
    ANTS_TAC THENL [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
                    REWRITE_TAC[]];
    X_GEN_TAC `t:num->K` THEN REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

let GROUP_COCYCLES_1_CROSSED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) f.
        group_module r G M act /\ f IN group_cocycles G M act 1
        ==> (!g. g IN group_carrier G
                 ==> f(\i:num. g) IN group_carrier(FST M)) /\
            (!g g'. g IN group_carrier G /\ g' IN group_carrier G
                    ==> f(\i:num. group_mul G g g') =
                        group_mul (FST M) (f(\i. g)) (act g (f(\i. g'))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `f IN group_cocycles (G:K group) (M:B group#(A->B->B)) (act:K->B->B) 1` THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_COCYCLES_1 th]) THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
  SIMP_TAC[RESTRICTION; GROUP_MUL]);;

let GROUP_COCYCLES_1_ID = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) c.
        group_module r G M act /\ c IN group_cocycles G M act 1
        ==> c(\i:num. group_id G) = group_id(FST M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  UNDISCH_TAC
   `c IN group_cocycles (G:K group) (M:B group#(A->B->B)) (act:K->B->B) 1` THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_COCYCLES_1 th]) THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`group_id G:K`; `group_id G:K`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_id G:K`) THEN
  SIMP_TAC[GROUP_ID; GROUP_MUL_LID; RESTRICTION] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_MUL_LCANCEL_IMP THEN
  MAP_EVERY EXISTS_TAC
   [`FST(M:B group#(A->B->B))`; `(c:(num->K)->B)(\i. group_id G)`] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID]);;

let GROUP_COBOUNDARIES_1 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) c.
        group_module r G M act
        ==> (c IN group_coboundaries G M act 1 <=>
             c IN group_carrier(FST(group_cochains G M 1)) /\
             RESTRICTION (group_carrier G) (\g. c(\i:num. g)) IN
             principal_crossed_homomorphisms G M act)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[REWRITE_RULE[GSYM ONE]
   (INST [`0`,`n:num`] (SPEC_ALL(CONJUNCT2 group_coboundaries)))] THEN
  REWRITE_TAC[group_image; IN_IMAGE; principal_crossed_homomorphisms;
              group_div] THEN
  REWRITE_TAC[GROUP_COCHAINS_0] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c0:(num->K)->B` (CONJUNCTS_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    CONJ_TAC THENL
     [MP_TAC(REWRITE_RULE[GSYM ONE] (ISPECL
       [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
        `0`; `\t:num->K. (x:B)`] GROUP_COBOUNDARY_IN_GROUP_COCHAINS)) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[GROUP_COCHAINS_0] THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `x:B` THEN
      ASM_SIMP_TAC[GROUP_COBOUNDARY_0_CONST; group_div] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION; IN_GROUP_TUPLES]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN DISCH_TAC THEN
    EXISTS_TAC `\t:num->K. (x:B)` THEN
    CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC GROUP_COCHAINS_1_EQ THEN
    MAP_EVERY EXISTS_TAC [`G:K group`; `M:B group#(A->B->B)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(REWRITE_RULE[GSYM ONE] (ISPECL
       [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
        `0`; `\t:num->K. (x:B)`] GROUP_COBOUNDARY_IN_GROUP_COCHAINS)) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[GROUP_COCHAINS_0] THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GROUP_COBOUNDARY_0_CONST; group_div; RESTRICTION;
                   IN_GROUP_TUPLES]]]);;

let GROUP_COBOUNDARIES_1_ALT = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B).
        group_coboundaries G M act 1 =
        IMAGE (group_coboundary G M act 0)
              (group_carrier(FST(group_cochains G M 0)))`,
  REWRITE_TAC[REWRITE_RULE[GSYM ONE]
   (INST [`0`,`n:num`] (SPEC_ALL(CONJUNCT2 group_coboundaries)))] THEN
  REWRITE_TAC[group_image]);;

let GROUP_COBOUNDARIES_1_DIV = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) c c'.
        group_module r G M act /\
        c IN group_carrier(FST(group_cochains G M 1)) /\
        c' IN group_carrier(FST(group_cochains G M 1))
        ==> (group_div (FST(group_cochains G M 1)) c c' IN
             group_coboundaries G M act 1 <=>
             ?x. x IN group_carrier(FST M) /\
                 !g. g IN group_carrier G
                     ==> c(\i:num. g) =
                         group_mul (FST M) (c'(\i:num. g))
                          (group_div (FST M) (act g x) x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (c:(num->K)->B) (\i:num. g) IN
            group_carrier(FST(M:B group#(A->B->B))) /\
            (c':(num->K)->B) (\i:num. g) IN group_carrier(FST M) /\
            group_div (FST(group_cochains G (M:B group#(A->B->B)) 1)) c c'
              (\i:num. g) =
            group_div (FST M) (c(\i:num. g)) (c'(\i:num. g))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(c:(num->K)->B) IN
       group_carrier(FST(group_cochains G (M:B group#(A->B->B)) 1))`;
      `(c':(num->K)->B) IN
       group_carrier(FST(group_cochains G (M:B group#(A->B->B)) 1))`] THEN
    REWRITE_TAC[group_div] THEN
    REWRITE_TAC[GROUP_COCHAINS] THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION; IN_GROUP_TUPLES] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_COBOUNDARIES_1 th]) THEN
  ASM_SIMP_TAC[GROUP_DIV] THEN
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE;
              RESTRICTION_EXTENSION] THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:K` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `x:B`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:K` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `c':(num->K)->B`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
  (MATCH_MP_TAC ABELIAN_GROUP_DIV_EQ ORELSE
   (CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABELIAN_GROUP_DIV_EQ)) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_DIV]);;

let GROUP_COBOUNDARIES_1_POINTWISE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) d m.
        group_module r G M act /\
        d IN group_carrier(FST(group_cochains G M 1)) /\
        m IN group_carrier(FST M) /\
        (!g. g IN group_carrier G
             ==> d(\i:num. g) = group_div (FST M) (act g m) m)
        ==> d IN group_coboundaries G M act 1`,
  PURE_REWRITE_TAC[group_div] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_COBOUNDARIES_1 th]) THEN
  ASM_REWRITE_TAC[principal_crossed_homomorphisms; group_div; IN_IMAGE] THEN
  EXISTS_TAC `m:B` THEN ASM_SIMP_TAC[RESTRICTION_EXTENSION]);;

let PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> principal_crossed_homomorphisms G M act SUBSET
            crossed_homomorphisms G M act`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; principal_crossed_homomorphisms; group_div;
              FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_coboundary (G:K group) (M:B group#(A->B->B)) (act:K->B->B) 0
      (\t:num->K. (x:B)) IN group_cocycles G M act 1`
  MP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `1`] GROUP_COBOUNDARIES_SUBSET_COCYCLES) THEN
    ASM_REWRITE_TAC[SUBSET; GROUP_COBOUNDARIES_1_ALT] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    REWRITE_TAC[GROUP_COCHAINS_0] THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_COCYCLES_1 th]) THEN
  ASM_SIMP_TAC[GROUP_COBOUNDARY_0_CONST; group_div] THEN
  MATCH_MP_TAC(TAUT `(q <=> r) ==> p /\ q ==> r`) THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION; IN_GROUP_TUPLES]);;

let GROUP_COHOMOLOGY_1 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> ?f. module_isomorphism r
                 (group_cohomology G M act 1,
                  quotient_module
                   (module_on (product_module (group_carrier G) (\g:K. M))
                              (crossed_homomorphisms G M act))
                   (principal_crossed_homomorphisms G M act)) f /\
                !c. c IN group_cocycles G M act 1
                    ==> f(group_cohomology_class G M act 1 c) =
                        right_coset
                         (subgroup_generated
                           (FST(product_module (group_carrier G) (\g:K. M)))
                           (crossed_homomorphisms G M act))
                         (principal_crossed_homomorphisms G M act)
                         (RESTRICTION (group_carrier G) (\g. c(\i:num. g)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(GEN_ALL(MATCH_MP GROUP_COCYCLES_1
   (ASSUME `group_module (r:A ring) (G:K group) (M:B group#(A->B->B))
                         (act:K->B->B)`))) THEN
  MP_TAC(GEN_ALL(MATCH_MP GROUP_COBOUNDARIES_1
   (ASSUME `group_module (r:A ring) (G:K group) (M:B group#(A->B->B))
                         (act:K->B->B)`))) THEN
  SUBGOAL_THEN
   `!x. x IN crossed_homomorphisms (G:K group) (M:B group#(A->B->B))
                                  (act:K->B->B)
        ==> x IN EXTENSIONAL (group_carrier G) /\
            !g. g IN group_carrier G ==> x g IN group_carrier(FST M)`
  MP_TAC THENL [SIMP_TAC[crossed_homomorphisms; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `group_carrier(G:K group)`;
                 `\g:K. (M:B group#(A->B->B))`] MODULE_PRODUCT_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`]
                MODULE_HOMOMORPHISM_GROUP_COCHAINS_1) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `1`] SUBMODULE_GROUP_COCYCLES) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `1`] SUBMODULE_GROUP_COBOUNDARIES) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `1`] GROUP_COBOUNDARIES_SUBSET_COCYCLES) THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `1`]
                GROUP_COCHAINS) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `1`]
                MODULE_GROUP_COCHAINS) THEN
  ASM_REWRITE_TAC[group_cohomology; module_on; GROUP_COHOMOLOGY_CLASS_ALT] THEN
  SPEC_TAC(`group_cochains (G:K group) (M:B group#(A->B->B)) 1`,
           `C:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))`) THEN
  SPEC_TAC(`product_module (group_carrier (G:K group))
                           (\g:K. M:B group#(A->B->B))`,
           `P:(K->B) group#(A->(K->B)->(K->B))`) THEN
  SPEC_TAC(`group_cocycles (G:K group) (M:B group#(A->B->B))
                           (act:K->B->B) 1`, `Z:((num->K)->B)->bool`) THEN
  SPEC_TAC(`group_coboundaries (G:K group) (M:B group#(A->B->B))
                               (act:K->B->B) 1`, `Bd:((num->K)->B)->bool`) THEN
  SPEC_TAC(`crossed_homomorphisms (G:K group) (M:B group#(A->B->B))
                                  (act:K->B->B)`, `Cr:(K->B)->bool`) THEN
  SPEC_TAC(`principal_crossed_homomorphisms (G:K group)
              (M:B group#(A->B->B)) (act:K->B->B)`, `PCr:(K->B)->bool`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`PCr:(K->B)->bool`; `Cr:(K->B)->bool`; `Bd:((num->K)->B)->bool`;
    `Z:((num->K)->B)->bool`; `P:(K->B) group`; `p:A->(K->B)->(K->B)`;
    `C:((num->K)->B) group`; `e:A->((num->K)->B)->((num->K)->B)`] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN
   `!x. x IN (Cr:(K->B)->bool)
        ==> RESTRICTION (group_tuples G 1) (\t:num->K. x(t 0)) IN
            group_carrier (C:((num->K)->B) group) /\
            RESTRICTION (group_carrier G)
             (\g. RESTRICTION (group_tuples G 1) (\t:num->K. x(t 0))
                    (\i:num. g)) = x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:K->B` THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(x:K->B) IN Cr`))) o check (fun th ->
         can (find_term ((=)
           `EXTENSIONAL (group_carrier (G:K group)):(K->B)->bool`))
             (concl th))) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[RESTRICTION; IN_GROUP_TUPLES; FUN_EQ_THM] THEN
    REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`; FORALL_UNWIND_THM2] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_EXTENSIONAL]) THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    TRY COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    lhs(concl th) = `group_carrier (C:((num->K)->B) group)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
    check (fun th -> rand(concl th) = `Z:((num->K)->B)->bool`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
    check (fun th -> rand(concl th) = `Cr:(K->B)->bool`)) THEN
  SUBGOAL_THEN
   `module (r:A ring) (subgroup_generated P (Cr:(K->B)->bool),
                       p:A->(K->B)->(K->B)) /\
    submodule r (subgroup_generated P Cr,p) (PCr:(K->B)->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_SUBMODULE; SUBMODULE_OF_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
    check (fun th -> rand(concl th) = `PCr:(K->B)->bool`) o
    check (fun th -> can
           (find_term ((=) `subgroup_generated P (Cr:(K->B)->bool)`))
           (concl th))) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated C (Z:((num->K)->B)->bool)) = Z /\
    group_carrier(subgroup_generated P (Cr:(K->B)->bool)) = Cr`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module (r:A ring) (subgroup_generated C (Z:((num->K)->B)->bool),
                       e:A->((num->K)->B)->((num->K)->B)) /\
    submodule r (subgroup_generated C Z,e) (Bd:((num->K)->B)->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_SUBMODULE; SUBMODULE_OF_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Bd:((num->K)->B)->bool) normal_subgroup_of subgroup_generated C Z /\
    (PCr:(K->B)->bool) normal_subgroup_of subgroup_generated P Cr /\
    Bd subgroup_of subgroup_generated C Z`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated C (Z:((num->K)->B)->bool)`;
    `e:A->((num->K)->B)->((num->K)->B)`; `Bd:((num->K)->B)->bool`;
    `subgroup_generated P (Cr:(K->B)->bool)`; `p:A->(K->B)->(K->B)`;
    `PCr:(K->B)->bool`;
    `\c:(num->K)->B. RESTRICTION (group_carrier (G:K group))
                                 (\g. c(\i:num. g):B)`]
   MODULE_HOMOMORPHISM_QUOTIENT_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`;
        `(subgroup_generated C (Z:((num->K)->B)->bool),
          e:A->((num->K)->B)->((num->K)->B))`;
        `(P:(K->B) group,p:A->(K->B)->(K->B))`; `Cr:(K->B)->bool`;
        `\c. RESTRICTION (group_carrier (G:K group)) (\g. c(\i:num. g):B)`]
       (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      MP_TAC(ISPECL
       [`r:A ring`;
        `(C:((num->K)->B) group,e:A->((num->K)->B)->((num->K)->B))`;
        `(P:(K->B) group,p:A->(K->B)->(K->B))`; `Z:((num->K)->B)->bool`;
        `\c. RESTRICTION (group_carrier (G:K group)) (\g. c(\i:num. g):B)`]
       (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE)) THEN
      ASM_REWRITE_TAC[FST; SND];
      ASM_MESON_TAC[]];
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep"))] THEN
  EXISTS_TAC `\X. right_coset (subgroup_generated P (Cr:(K->B)->bool)) PCr
                 (RESTRICTION (group_carrier (G:K group))
                   (\g. ((@x. x IN X):(num->K)->B) (\i:num. g):B))` THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_KERNEL_IMAGE THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN
  REWRITE_TAC[quotient_module; FST] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:(num->K)->B` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP];
    X_GEN_TAC `y:K->B` THEN DISCH_TAC THEN
    EXISTS_TAC `right_coset (subgroup_generated C (Z:((num->K)->B)->bool)) Bd
                  (RESTRICTION (group_tuples (G:K group) 1)
                               (\t:num->K. (y:K->B)(t 0)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `RESTRICTION (group_tuples (G:K group) 1)
                               (\t:num->K. (y:K->B)(t 0))` THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]]]);;

let GROUP_COHOMOLOGY_1_TRIVIAL = prove
 (`!r G (M:B group#(A->B->B)).
        module r M
        ==> ?f. module_isomorphism r
                 (group_cohomology G M (\g x. x) 1,
                  module_on (product_module (group_carrier G) (\g:K. M))
                            {f | f IN EXTENSIONAL (group_carrier G) /\
                                 group_homomorphism (G,FST M) f}) f /\
                !c. c IN group_cocycles G M (\g x. x) 1
                    ==> f(group_cohomology_class G M (\g x. x) 1 c) =
                        RESTRICTION (group_carrier G) (\g. c(\i:num. g))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `G:K group` o
              MATCH_MP GROUP_MODULE_TRIVIAL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_COHOMOLOGY_1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_COCYCLES_1) THEN
  REWRITE_TAC[CROSSED_HOMOMORPHISMS_TRIVIAL;
              PRINCIPAL_CROSSED_HOMOMORPHISMS_TRIVIAL] THEN
  SUBGOAL_THEN
   `{RESTRICTION (group_carrier G)
                 (\g:K. group_id(FST(M:B group#(A->B->B))))} =
    {group_id(FST(module_on (product_module (group_carrier G) (\g:K. M))
                  {f | f IN EXTENSIONAL (group_carrier G) /\
                       group_homomorphism (G,FST M) f}))}`
  SUBST1_TAC THENL
   [REWRITE_TAC[MODULE_ON; CONJUNCT2 SUBGROUP_GENERATED; product_module;
                PRODUCT_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL MODULE_ON))] THEN
  ABBREV_TAC
   `N = module_on
         (product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))
         {f | f IN EXTENSIONAL (group_carrier G) /\
              group_homomorphism (G,FST M) f}` THEN
  DISCH_THEN(fun cyc -> DISCH_THEN(fun sub ->
    SUBGOAL_THEN
     `module r (N:(K->B) group#(A->(K->B)->(K->B))) /\
      !c. c IN group_cocycles G (M:B group#(A->B->B)) (\g x. x) 1
          ==> RESTRICTION (group_carrier G) (\g:K. c(\i:num. g)) IN
              group_carrier(FST N)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "N" THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_MODULE_ON THEN REWRITE_TAC[sub] THEN
        REWRITE_TAC[MODULE_PRODUCT_MODULE] THEN ASM_REWRITE_TAC[];
        SIMP_TAC[cyc; MATCH_MP CARRIER_MODULE_ON_SUBMODULE sub]];
      ALL_TAC])) THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:(((num->K)->B)->bool)->(K->B)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(N:(K->B) group#(A->(K->B)->(K->B)))`;
    `SND(N:(K->B) group#(A->(K->B)->(K->B)))`;
    `{group_id(FST(N:(K->B) group#(A->(K->B)->(K->B))))}`;
    `FST(N:(K->B) group#(A->(K->B)->(K->B)))`;
    `SND(N:(K->B) group#(A->(K->B)->(K->B)))`; `\x:K->B. x`]
   QUOTIENT_MODULE_UNIVERSAL) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(N:(K->B) group#(A->(K->B)->(K->B)))`;
    `SND(N:(K->B) group#(A->(K->B)->(K->B)))`] SUBMODULE_TRIVIAL) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_HOMOMORPHISM_ID] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SING_SUBSET; group_kernel; IN_ELIM_THM; GROUP_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:((K->B)->bool)->K->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(h:((K->B)->bool)->K->B) o
              (f1:(((num->K)->B)->bool)->(K->B)->bool)` THEN
  REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `quotient_module (N:(K->B) group#(A->(K->B)->(K->B)))
                                {group_id(FST N)}` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_KERNEL_IMAGE THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN
    REWRITE_TAC[quotient_module; FST] THEN
    SIMP_TAC[QUOTIENT_GROUP; TRIVIAL_NORMAL_SUBGROUP_OF] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC;
                EXISTS_IN_GSPEC] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[RIGHT_COSET_TRIVIAL; GROUP_ID];
      ASM_MESON_TAC[]];
    ASM_SIMP_TAC[]]);;

let TRIVIAL_GROUP_COHOMOLOGY_1 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> (trivial_group(FST(group_cohomology G M act 1)) <=>
             crossed_homomorphisms G M act =
             principal_crossed_homomorphisms G M act)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `isomorphic_module r
     (group_cohomology G (M:B group#(A->B->B)) (act:K->B->B) 1,
      quotient_module
       (module_on (product_module (group_carrier G) (\g:K. M))
                  (crossed_homomorphisms G M act))
       (principal_crossed_homomorphisms G M act))`
   (fun th -> REWRITE_TAC[MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY th;
                          module_on])
  THENL
   [REWRITE_TAC[isomorphic_module] THEN ASM_MESON_TAC[GROUP_COHOMOLOGY_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `group_carrier G:K->bool`;
                 `\g:K. (M:B group#(A->B->B))`] MODULE_PRODUCT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`,
           `Z:(K->B)->bool`) THEN
  SPEC_TAC(`principal_crossed_homomorphisms G (M:B group#(A->B->B))
              (act:K->B->B)`,
           `Bp:(K->B)->bool`) THEN
  SPEC_TAC(`product_module (group_carrier G) (\g:K. (M:B group#(A->B->B)))`,
           `P:(K->B) group#(A->(K->B)->(K->B))`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`PG:(K->B) group`; `Pe:A->(K->B)->(K->B)`; `Bp:(K->B)->bool`;
    `Z:(K->B)->bool`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(subgroup_generated PG Z,Pe):
                    (K->B) group#(A->(K->B)->(K->B))`;
                 `Bp:(K->B)->bool`] TRIVIAL_QUOTIENT_MODULE_EQ) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; SUBMODULE_OF_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[trivial_group] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_MESON_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBMODULE_IMP_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* Degree 2. A 2-cochain is determined by its values c(g,h) on pairs, and    *)
(* the coboundaries of 1-cochains and of 2-cochains are                      *)
(*                                                                           *)
(*   (d b)(g,h) = g b(h) - b(g h) + b(g),                                    *)
(*   (d c)(g,h,k) = g c(h,k) - c(g h,k) + c(g,h k) - c(g,h).                 *)
(*                                                                           *)
(* So c is a 2-cocycle iff g c(h,k) + c(g,h k) = c(g h,k) + c(g,h), and then *)
(* c(g,1) = g c(1,1).                                                        *)
(* ------------------------------------------------------------------------- *)

let GROUP_COCHAINS_2_PAIR = prove
 (`!G (M:B group#(A->B->B)) c.
        c IN group_carrier(FST(group_cochains G M 2))
        ==> !t:num->K. c t = c(\i:num. if i = 0 then t 0 else t 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  STRIP_TAC THEN X_GEN_TAC `t:num->K` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[ARITH_RULE `(i:num) < 2 <=> i = 0 \/ i = 1`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `~((1:num) = 0)`]);;

let GROUP_COCHAINS_2_EQ = prove
 (`!G (M:B group#(A->B->B)) c c'.
        c IN group_carrier(FST(group_cochains G M 2)) /\
        c' IN group_carrier(FST(group_cochains G M 2)) /\
        (!g h:K. g IN group_carrier G /\ h IN group_carrier G
                 ==> c(\i:num. if i = 0 then g else h) =
                     c'(\i. if i = 0 then g else h))
        ==> c = c'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:num->K` THEN
  ASM_CASES_TAC `(t:num->K) IN group_tuples G 2` THENL
   [ALL_TAC;
    RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_COCHAINS; IN_EXTENSIONAL]) THEN
    ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`;
                 `c':(num->K)->B`] GROUP_COCHAINS_2_PAIR) THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`;
                 `c:(num->K)->B`] GROUP_COCHAINS_2_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `(t:num->K) IN group_tuples G 2` THEN
  REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_TAC THEN CONJ_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC);;

let GROUP_COCHAINS_2_VALUE = prove
 (`!G (M:B group#(A->B->B)) c.
        c IN group_carrier(FST(group_cochains G M 2))
        ==> !g h:K. g IN group_carrier G /\ h IN group_carrier G
                    ==> c(\i:num. if i = 0 then g else h) IN
                        group_carrier(FST M)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COCHAINS_VALUE THEN
  MAP_EVERY EXISTS_TAC [`G:K group`; `2`] THEN
  ASM_REWRITE_TAC[GROUP_TUPLES_PAIR]);;

let GROUP_COBOUNDARY_1_APPLY = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) b t.
        group_module r G M act /\
        b IN group_carrier(FST(group_cochains G M 1)) /\
        t IN group_tuples G 2
        ==> group_coboundary G M act 1 b t =
            group_mul (FST M) (act (t 0) (b(\i:num. t 1)))
             (group_mul (FST M)
               (group_inv (FST M) (b(\i. group_mul G (t 0) (t 1))))
               (b(\i. t 0)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `(t:num->K) 0 IN group_carrier G /\ t 1 IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(t:num->K) IN group_tuples G 2` THEN
    REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:K. x IN group_carrier G
          ==> (b:(num->K)->B)(\i:num. x) IN
              group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `b IN group_carrier(FST(group_cochains (G:K group)
                               (M:B group#(A->B->B)) 1))` THEN
    REWRITE_TAC[IN_GROUP_COCHAINS] THEN
    STRIP_TAC THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_GROUP_TUPLES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`; `1`;
                 `b:(num->K)->B`; `t:num->K`] GROUP_COBOUNDARY_APPLY) THEN
  ASM_REWRITE_TAC[ARITH_RULE `SUC 1 = 2`] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`;
                 `b:(num->K)->B`] GROUP_COCHAINS_1_POINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN
  REWRITE_TAC[o_THM; group_tuple_merge; ARITH] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_NUMSEG_1
    (find_term (can (term_match []
      `group_sum (G:B group) (0..1) (f:num->B)`)) w))) THEN
  CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ARITH] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let GROUP_COBOUNDARY_2_APPLY = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) c t.
        group_module r G M act /\
        c IN group_carrier(FST(group_cochains G M 2)) /\
        t IN group_tuples G 3
        ==> group_coboundary G M act 2 c t =
            group_mul (FST M)
             (act (t 0) (c(\i:num. if i = 0 then t 1 else t 2)))
             (group_mul (FST M)
               (group_inv (FST M)
                 (c(\i. if i = 0 then group_mul G (t 0) (t 1) else t 2)))
               (group_mul (FST M)
                 (c(\i. if i = 0 then t 0 else group_mul G (t 1) (t 2)))
                 (group_inv (FST M) (c(\i. if i = 0 then t 0 else t 1)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `(t:num->K) 0 IN group_carrier G /\ t 1 IN group_carrier G /\
                t 2 IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(t:num->K) IN group_tuples G 3` THEN
    REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:K. x IN group_carrier G /\ y IN group_carrier G
            ==> (c:(num->K)->B)(\i:num. if i = 0 then x else y) IN
                group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `c IN group_carrier(FST(group_cochains (G:K group)
                               (M:B group#(A->B->B)) 2))` THEN
    REWRITE_TAC[IN_GROUP_COCHAINS] THEN
    STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_GROUP_TUPLES] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`; `2`;
                 `c:(num->K)->B`; `t:num->K`] GROUP_COBOUNDARY_APPLY) THEN
  ASM_REWRITE_TAC[ARITH_RULE `SUC 2 = 3`] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`;
                 `c:(num->K)->B`] GROUP_COCHAINS_2_PAIR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN
  REWRITE_TAC[o_THM; group_tuple_merge; ARITH] THEN
  SUBGOAL_THEN `0..2 = 0..SUC 1` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH]; ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
    ABELIAN_GROUP_SUM_NUMSEG_SUC_LEFT
    (find_term (can (term_match []
      `group_sum (G:B group) (0..SUC 1) (f:num->B)`)) w))) THEN
  CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ARITH] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_NUMSEG_1
    (find_term (can (term_match []
      `group_sum (G:B group) (0..1) (f:num->B)`)) w))) THEN
  REWRITE_TAC[o_THM] THEN
  REWRITE_TAC[ARITH] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let GROUP_COCYCLES_2 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) c.
        group_module r G M act
        ==> (c IN group_cocycles G M act 2 <=>
             c IN group_carrier(FST(group_cochains G M 2)) /\
             !g h k. g IN group_carrier G /\ h IN group_carrier G /\
                     k IN group_carrier G
                     ==> group_mul (FST M)
                          (act g (c(\i:num. if i = 0 then h else k)))
                          (c(\i. if i = 0 then g else group_mul G h k)) =
                         group_mul (FST M)
                          (c(\i. if i = 0 then group_mul G g h else k))
                          (c(\i. if i = 0 then g else h)))`,
  let lemma = prove
   (`!G x a b d:A.
          abelian_group G /\ x IN group_carrier G /\ a IN group_carrier G /\
          b IN group_carrier G /\ d IN group_carrier G
          ==> (group_mul G x (group_mul G (group_inv G a)
                                           (group_mul G b (group_inv G d))) =
               group_id G <=>
               group_mul G x b = group_mul G a d)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul G x (group_mul G (group_inv G a)
                                 (group_mul G b (group_inv G d))) =
      group_mul G (group_mul G x b) (group_inv G (group_mul G a d)):A`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_MUL] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ABELIAN_GROUP_MUL_AC]) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ASM_SIMP_TAC[REWRITE_RULE[group_div] GROUP_DIV_EQ_ID; GROUP_MUL]]) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `c IN group_carrier(FST(group_cochains (G:K group)
                                (M:B group#(A->B->B)) 2))` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_COCHAINS_2_VALUE) THEN
  SUBGOAL_THEN
   `group_coboundary G M act 2 c =
    group_id(FST(group_cochains G M (SUC 2))) <=>
    !t. t IN group_tuples G 3
        ==> group_coboundary (G:K group) (M:B group#(A->B->B)) (act:K->B->B)
                             2 c t = group_id(FST M)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GROUP_COCHAINS] THEN
    REWRITE_TAC[group_coboundary; RESTRICTION_EXTENSION;
                ARITH_RULE `SUC 2 = 3`] THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `c:(num->K)->B`] GROUP_COBOUNDARY_2_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!t:num->K. t IN group_tuples G 3
               ==> t 0 IN group_carrier G /\ t 1 IN group_carrier G /\
                   t 2 IN group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GROUP_TUPLES] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:num->K. t IN group_tuples G 3
     ==> (group_mul (FST M)
           (act (t 0) (c(\i:num. if i = 0 then t 1 else t 2)))
           (group_mul (FST M)
             (group_inv (FST M)
               (c(\i. if i = 0 then group_mul G (t 0) (t 1) else t 2)))
             (group_mul (FST M)
               (c(\i. if i = 0 then t 0 else group_mul G (t 1) (t 2)))
               (group_inv (FST M) (c(\i. if i = 0 then t 0 else t 1))))) =
          group_id(FST(M:B group#(A->B->B))) <=>
          group_mul (FST M)
           ((act:K->B->B) (t 0) (c(\i:num. if i = 0 then t 1 else t 2)))
           (c(\i. if i = 0 then t 0 else group_mul G (t 1) (t 2))) =
          group_mul (FST M)
           (c(\i. if i = 0 then group_mul G (t 0) (t 1) else t 2))
           (c(\i. if i = 0 then t 0 else t 1)))`
  (fun th -> SIMP_TAC[th]) THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:num->K`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC lemma THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:K`; `h:K`; `k:K`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `\i:num. if i = 0 then g else if i = 1 then h else k:K`) THEN
    REWRITE_TAC[IN_GROUP_TUPLES; ARITH] THEN ANTS_TAC THENL
     [GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:num->K`) THEN ASM_REWRITE_TAC[]]);;

let GROUP_COCYCLES_2_UNIT = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) c g.
        group_module r G M act /\ c IN group_cocycles G M act 2 /\
        g IN group_carrier G
        ==> c(\i:num. if i = 0 then g else group_id G) =
            act g (c(\i. if i = 0 then group_id G else group_id G))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `act:K->B->B`;
    `c:(num->K)->B`; `g:K`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
              MATCH_MP GROUP_MODULE_ACTION) THEN
  UNDISCH_TAC
   `c IN group_cocycles (G:K group) (V:B group,e:A->B->B) (act:K->B->B) 2` THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_COCYCLES_2 th]) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
              MATCH_MP GROUP_COCHAINS_2_VALUE) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`g:K`; `group_id G:K`; `group_id G:K`]) THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID; GROUP_MUL_RCANCEL; GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Functoriality in the coefficients. A homomorphism u of G-modules from M   *)
(* to N acts on cochains by composition (group_cochain_map G n u, restricted *)
(* to the n-tuples), r-linearly and commuting with d, so it maps cocycles to *)
(* cocycles and coboundaries to coboundaries. The induced map                *)
(* group_cohomology_map G N act' n u on H^n sends a class to the class of    *)
(* the image of a representative chosen by @; it is r-linear and takes the   *)
(* class of c to the class of u o c. The identity induces the identity and   *)
(* composites induce composites; the induced map depends on u only through   *)
(* its values on the carrier; and mutually inverse homomorphisms of          *)
(* G-modules induce mutually inverse isomorphisms, so that an isomorphism of *)
(* G-modules induces isomorphisms of all the H^n. In degree 0 the induced    *)
(* map is u on the invariants. The sum of two homomorphisms induces the sum  *)
(* of the induced maps, and multiplication by k on M induces multiplication  *)
(* by k on H^n.                                                              *)
(* ------------------------------------------------------------------------- *)

let group_cochain_map = new_definition
 `group_cochain_map (G:K group) n (u:B->C) (c:(num->K)->B) =
        RESTRICTION (group_tuples G n) (\t. u(c t))`;;

let GROUP_COCHAIN_MAP_ID = prove
 (`!G (M:B group#(A->B->B)) n c.
        c IN group_carrier(FST(group_cochains (G:K group) M n))
        ==> group_cochain_map G n (\x. x) c = c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  REWRITE_TAC[group_cochain_map; RESTRICTION_UNIQUE] THEN
  SIMP_TAC[EXTENSIONAL; IN_ELIM_THM; IN_EXTENSIONAL]);;

let GROUP_COCHAIN_MAP_COMPOSE = prove
 (`!G n (u:B->C) (v:C->D) (c:(num->K)->B).
        group_cochain_map G n (v o u) c =
        group_cochain_map G n v (group_cochain_map G n u c)`,
  REWRITE_TAC[group_cochain_map; RESTRICTION_EXTENSION; o_THM] THEN
  SIMP_TAC[RESTRICTION]);;

let GROUP_COCHAIN_MAP_IN_GROUP_COCHAINS = prove
 (`!G (M:B group#(A->B->B)) (N:C group#(A->C->C)) n (u:B->C) c.
        (!x. x IN group_carrier(FST M) ==> u x IN group_carrier(FST N)) /\
        c IN group_carrier(FST(group_cochains (G:K group) M n))
        ==> group_cochain_map G n u c IN
            group_carrier(FST(group_cochains G N n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `c IN group_carrier(FST(group_cochains (G:K group)
                                (M:B group#(A->B->B)) n))` THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  STRIP_TAC THEN REWRITE_TAC[group_cochain_map] THEN
  MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN
  CONJ_TAC THEN ASM_SMT_TAC[]);;

let MODULE_HOMOMORPHISM_GROUP_COCHAIN_MAP = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) n u.
        module_homomorphism r (M,N) u
        ==> module_homomorphism r
             (group_cochains (G:K group) M n,group_cochains G N n)
             (group_cochain_map G n u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE
   [module_homomorphism; group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; GSYM CONJ_ASSOC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COCHAIN_MAP_IN_GROUP_COCHAINS THEN
    EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `N:C group#(A->C->C)`; `n:num`]
                GROUP_COCHAINS) THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `n:num`]
                GROUP_COCHAINS) THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; group_cochain_map; RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION] THEN ASM_SIMP_TAC[]);;

let GROUP_COBOUNDARY_COCHAIN_MAP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':K->C->C) u n c.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        c IN group_carrier(FST(group_cochains G M n))
        ==> group_coboundary G N act' n (group_cochain_map G n u c) =
            group_cochain_map G (SUC n) u (group_coboundary G M act n c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_module_homomorphism] THEN
  STRIP_TAC THEN
  MP_TAC(MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP (ASSUME
   `group_module (r:A ring) (G:K group) (N:C group#(A->C->C))
                 (act':K->C->C)`)) THEN
  MP_TAC(MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP (ASSUME
   `group_module (r:A ring) (G:K group) (M:B group#(A->B->B))
                 (act:K->B->B)`)) THEN
  STRIP_ASSUME_TAC(MATCH_MP GROUP_MODULE_ACTION (ASSUME
   `group_module (r:A ring) (G:K group) (M:B group#(A->B->B))
                 (act:K->B->B)`)) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism (FST(M:B group#(A->B->B)),FST(N:C group#(A->C->C)))
                       (u:B->C)`
  ASSUME_TAC THENL [ASM_SMT_TAC[module_homomorphism]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_COCHAINS]) THEN
  REWRITE_TAC[group_coboundary; group_cochain_map; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_TUPLES_SUC]) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`FST(M:B group#(A->B->B))`; `FST(N:C group#(A->C->C))`; `n:num`;
    `u:B->C`; `\k. (c:(num->K)->B)(group_tuple_merge (G:K group) k t)`]
   ABELIAN_GROUP_SUM_SIGNED_HOMOMORPHIC_IMAGE)) THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_TUPLE_MERGE_IN_GROUP_TUPLES; GROUP_SUM]);;

let COCHAIN_HOMOMORPHISM_GROUP_COCHAIN_MAP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
     (act':K->C->C) u.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') u
        ==> cochain_homomorphism r
             ((group_cochains G M,group_coboundary G M act),
              (group_cochains G N,group_coboundary G N act'))
             (\n. group_cochain_map G n u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cochain_homomorphism] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_COCHAIN_MAP THEN
    ASM_SMT_TAC[group_module_homomorphism];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_COBOUNDARY_COCHAIN_MAP THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]]);;

let GROUP_COCHAIN_MAP_COCYCLES = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':K->C->C) u n c.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        c IN group_cocycles G M act n
        ==> group_cochain_map G n u c IN group_cocycles G N act' n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:C group#(A->C->C)`; `act':K->C->C`;
                 `u:B->C`] COCHAIN_HOMOMORPHISM_GROUP_COCHAIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] COCHAIN_HOMOMORPHISM_COCYCLES)) THEN
  REWRITE_TAC[COCHAIN_COCYCLES_GROUP_COCHAINS] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let GROUP_COCHAIN_MAP_COBOUNDARIES = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':K->C->C) u n c.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        c IN group_coboundaries G M act n
        ==> group_cochain_map G n u c IN group_coboundaries G N act' n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:C group#(A->C->C)`; `act':K->C->C`;
                 `u:B->C`] COCHAIN_HOMOMORPHISM_GROUP_COCHAIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] COCHAIN_HOMOMORPHISM_COBOUNDARIES)) THEN
  REWRITE_TAC[COCHAIN_COBOUNDARIES_GROUP_COCHAINS] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let group_cohomology_map = new_definition
 `group_cohomology_map (G:K group) (N:C group#(A->C->C)) (act':K->C->C) n
                       (u:B->C) (x:((num->K)->B)->bool) =
        group_cohomology_class G N act' n
         (group_cochain_map G n u (@c. c IN x))`;;

let COCHAIN_COHOMOLOGY_MAP_GROUP_COCHAINS = prove
 (`!G (N:C group#(A->C->C)) (act':K->C->C) n (u:B->C).
        cochain_cohomology_map
         (group_cochains G N,group_coboundary G N act') n
         (\n. group_cochain_map G n u) =
        group_cohomology_map G N act' n u`,
  REWRITE_TAC[FUN_EQ_THM; cochain_cohomology_map; group_cohomology_map;
              COCHAIN_COHOMOLOGY_CLASS_GROUP_COCHAINS]);;

let GROUP_COHOMOLOGY_MAP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':K->C->C) u n.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') u
        ==> module_homomorphism r
             (group_cohomology G M act n,group_cohomology G N act' n)
             (group_cohomology_map G N act' n u) /\
            !c. c IN group_cocycles G M act n
                ==> group_cohomology_map G N act' n u
                     (group_cohomology_class G M act n c) =
                    group_cohomology_class G N act' n
                     (group_cochain_map G n u c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cochain_complex r
     (group_cochains G (M:B group#(A->B->B)),
      group_coboundary G M (act:K->B->B)) /\
    cochain_complex r
     (group_cochains G (N:C group#(A->C->C)),
      group_coboundary G N (act':K->C->C)) /\
    cochain_homomorphism r
     ((group_cochains G M,group_coboundary G M act),
      (group_cochains G N,group_coboundary G N act'))
     (\n. group_cochain_map G n (u:B->C))`
  MP_TAC THENL
   [ASM_SIMP_TAC[COCHAIN_COMPLEX_GROUP_COCHAINS;
                 COCHAIN_HOMOMORPHISM_GROUP_COCHAIN_MAP];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o MATCH_MP COCHAIN_COHOMOLOGY_MAP) THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_GROUP_COCHAINS;
              COCHAIN_COHOMOLOGY_MAP_GROUP_COCHAINS;
              COCHAIN_COHOMOLOGY_CLASS_GROUP_COCHAINS;
              COCHAIN_COCYCLES_GROUP_COCHAINS]);;

let GROUP_COHOMOLOGY_MAP_ID = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n x.
        group_module r G M act /\
        x IN group_carrier(FST(group_cohomology G M act n))
        ==> group_cohomology_map G M act n (\y. y) x = x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM COCHAIN_COHOMOLOGY_MAP_GROUP_COCHAINS] THEN
  MATCH_MP_TAC COCHAIN_COHOMOLOGY_MAP_ID THEN EXISTS_TAC `r:A ring` THEN
  ASM_SIMP_TAC[COCHAIN_COMPLEX_GROUP_COCHAINS;
               COCHAIN_COHOMOLOGY_GROUP_COCHAINS;
               COCHAIN_COCYCLES_GROUP_COCHAINS] THEN
  REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN
  MESON_TAC[GROUP_COCHAIN_MAP_ID]);;

let GROUP_COHOMOLOGY_MAP_COMPOSE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':K->C->C) (P:D group#(A->D->D)) (act'':K->D->D) u v n x.
        group_module r G M act /\ group_module r G N act' /\
        group_module r G P act'' /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        group_module_homomorphism r G (N,P) (act',act'') v /\
        x IN group_carrier(FST(group_cohomology G M act n))
        ==> group_cohomology_map G P act'' n (v o u) x =
            group_cohomology_map G P act'' n v
             (group_cohomology_map G N act' n u x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cochain_complex r
     (group_cochains G (M:B group#(A->B->B)),
      group_coboundary G M (act:K->B->B)) /\
    cochain_complex r
     (group_cochains G (N:C group#(A->C->C)),
      group_coboundary G N (act':K->C->C)) /\
    cochain_complex r
     (group_cochains G (P:D group#(A->D->D)),
      group_coboundary G P (act'':K->D->D)) /\
    cochain_homomorphism r
     ((group_cochains G M,group_coboundary G M act),
      (group_cochains G N,group_coboundary G N act'))
     (\n. group_cochain_map G n (u:B->C)) /\
    cochain_homomorphism r
     ((group_cochains G N,group_coboundary G N act'),
      (group_cochains G P,group_coboundary G P act''))
     (\n. group_cochain_map G n (v:C->D)) /\
    x IN group_carrier
          (FST(cochain_cohomology
                (group_cochains G M,group_coboundary G M act) n))`
  MP_TAC THENL
   [ASM_SIMP_TAC[COCHAIN_COMPLEX_GROUP_COCHAINS;
                 COCHAIN_HOMOMORPHISM_GROUP_COCHAIN_MAP;
                 COCHAIN_COHOMOLOGY_GROUP_COCHAINS];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COCHAIN_COHOMOLOGY_MAP_COMPOSE) THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_MAP_GROUP_COCHAINS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[group_cohomology_map; cochain_cohomology_map;
              COCHAIN_COHOMOLOGY_CLASS_GROUP_COCHAINS; o_THM;
              GROUP_COCHAIN_MAP_COMPOSE]);;

let GROUP_COHOMOLOGY_MAP_EQ = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':K->C->C) u v n x.
        group_module r G M act /\
        (!y. y IN group_carrier(FST M) ==> u y = v y) /\
        x IN group_carrier(FST(group_cohomology G M act n))
        ==> group_cohomology_map G N act' n u x =
            group_cohomology_map G N act' n v x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM COCHAIN_COHOMOLOGY_MAP_GROUP_COCHAINS] THEN
  MATCH_MP_TAC COCHAIN_COHOMOLOGY_MAP_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `(group_cochains G (M:B group#(A->B->B)),
      group_coboundary G M (act:K->B->B))`] THEN
  ASM_SIMP_TAC[COCHAIN_COMPLEX_GROUP_COCHAINS;
               COCHAIN_COHOMOLOGY_GROUP_COCHAINS;
               COCHAIN_COCYCLES_GROUP_COCHAINS] THEN
  REWRITE_TAC[group_cochain_map; RESTRICTION_EXTENSION; group_cocycles;
              group_kernel; IN_ELIM_THM; IN_GROUP_COCHAINS] THEN
  ASM_MESON_TAC[]);;

let MODULE_ISOMORPHISMS_GROUP_COHOMOLOGY_MAP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':K->C->C) f g n.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') f /\
        group_module_homomorphism r G (N,M) (act',act) g /\
        (!x. x IN group_carrier(FST M) ==> g(f x) = x) /\
        (!y. y IN group_carrier(FST N) ==> f(g y) = y)
        ==> module_isomorphisms r
             (group_cohomology G M act n,group_cohomology G N act' n)
             (group_cohomology_map G N act' n f,
              group_cohomology_map G M act n g)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM COCHAIN_COHOMOLOGY_MAP_GROUP_COCHAINS;
              GSYM COCHAIN_COHOMOLOGY_GROUP_COCHAINS] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_COCHAIN_COHOMOLOGY_MAP THEN
  ASM_SIMP_TAC[COCHAIN_COMPLEX_GROUP_COCHAINS;
               COCHAIN_HOMOMORPHISM_GROUP_COCHAIN_MAP;
               COCHAIN_COCYCLES_GROUP_COCHAINS] THEN
  REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM;
              IN_GROUP_COCHAINS; IN_EXTENSIONAL] THEN
  REWRITE_TAC[group_cochain_map; RESTRICTION_UNIQUE; EXTENSIONAL;
              IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let MODULE_ISOMORPHISM_GROUP_COHOMOLOGY_MAP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':K->C->C) f n.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') f /\
        module_isomorphism r (M,N) f
        ==> module_isomorphism r
             (group_cohomology G M act n,group_cohomology G N act' n)
             (group_cohomology_map G N act' n f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `act:K->B->B`; `act':K->C->C`;
                 `f:B->C`] GROUP_MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C->B` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_IMP_ISOMORPHISM THEN
  EXISTS_TAC
   `group_cohomology_map G (M:B group#(A->B->B)) (act:K->B->B) n
       (g:C->B)` THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_GROUP_COHOMOLOGY_MAP THEN
  ASM_REWRITE_TAC[]);;

let GROUP_COHOMOLOGY_MAP_0 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':K->C->C) u x.
        group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        x IN group_invariants G M act
        ==> group_cohomology_map G N act' 0 u {\t:num->K. x} = {\t. u x}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_cohomology_map; IN_SING; SELECT_REFL;
              group_cochain_map; GROUP_TUPLES_0; RESTRICTION_UNIV] THEN
  MATCH_MP_TAC GROUP_COHOMOLOGY_0_CLASS THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(x:B) IN group_invariants G (M:B group#(A->B->B)) (act:K->B->B)` THEN
  UNDISCH_TAC `group_module_homomorphism r G
                (M:B group#(A->B->B),N:C group#(A->C->C))
                (act:K->B->B,act':K->C->C) u` THEN
  REWRITE_TAC[group_module_homomorphism; group_invariants; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
    ASM_MESON_TAC[]]);;

let GROUP_COHOMOLOGY_MAP_POINTWISE_MUL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':K->C->C) u v n x.
     group_module r G M act /\ group_module r G N act' /\
     group_module_homomorphism r G (M,N) (act,act') u /\
     group_module_homomorphism r G (M,N) (act,act') v /\
     x IN group_carrier(FST(group_cohomology G M act n))
     ==> group_cohomology_map G N act' n
           (\y. group_mul (FST N) (u y) (v y)) x =
         group_mul (FST(group_cohomology G N act' n))
           (group_cohomology_map G N act' n u x)
           (group_cohomology_map G N act' n v x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `n:num`; `x:((num->K)->B)->bool`]
    GROUP_COHOMOLOGY_REPRESENTATIVE) THEN
  ASM_REWRITE_TAC[] THEN ABBREV_TAC `c = @c:(num->K)->B. c IN x` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_cohomology_map] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act':K->C->C`; `n:num`] GROUP_COHOMOLOGY_CLASS_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(SPECL
   [`group_cochain_map (G:K group) n (u:B->C) (c:(num->K)->B)`;
    `group_cochain_map (G:K group) n (v:B->C) (c:(num->K)->B)`]
        (CONJUNCT1 th))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_COCHAIN_MAP_COCYCLES THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `N:C group#(A->C->C)`; `n:num`]
    GROUP_COCHAINS) THEN
  DISCH_THEN(fun th -> REWRITE_TAC
   [CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))]) THEN
  REWRITE_TAC[group_cochain_map; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]);;

let GROUP_COHOMOLOGY_MAP_POW = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n k y.
        group_module r G M act /\
        y IN group_carrier(FST(group_cohomology G M act n))
        ==> group_cohomology_map G M act n (\x. group_pow (FST M) x k) y =
            group_pow (FST(group_cohomology G M act n)) y k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[GROUP_NPOW] o SPEC `&k:int` o
    MATCH_MP GROUP_MODULE_HOMOMORPHISM_ZPOWERING) THEN
  UNDISCH_TAC
   `y IN group_carrier(FST(group_cohomology (G:K group)
          (M:B group#(A->B->B)) (act:K->B->B) n))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `n:num`] CARRIER_GROUP_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->K)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `\x. group_pow (FST(M:B group#(A->B->B))) x k`; `n:num`]
                GROUP_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c:(num->K)->B` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `n:num`; `c:(num->K)->B`; `k:num`]
                GROUP_COHOMOLOGY_CLASS_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  AP_TERM_TAC THEN REWRITE_TAC[group_cochain_map; GROUP_COCHAINS_POW]);;

(* ------------------------------------------------------------------------- *)
(* Short exact sequences of coefficients. A short exact sequence 0 -> M1 ->  *)
(* M2 -> M3 -> 0 of modules gives one of the modules of cochains in every    *)
(* degree: a cochain with values in the image of a map is lifted pointwise   *)
(* by group_cochain_preimage, which chooses a preimage of each value, and    *)
(* composition with an injective map is injective. For G-modules it is a     *)
(* short exact sequence of the complexes of cochains.                        *)
(* ------------------------------------------------------------------------- *)

let group_cochain_preimage = new_definition
 `group_cochain_preimage (G:K group) n (M:B group#(A->B->B)) (f:B->C) c =
        RESTRICTION (group_tuples G n)
         (\t. @x. x IN group_carrier(FST M) /\ f x = (c:(num->K)->C) t)`;;

let GROUP_COCHAIN_PREIMAGE = prove
 (`!G (M:B group#(A->B->B)) (N:C group#(A->C->C)) n (f:B->C) c.
        c IN group_carrier(FST(group_cochains (G:K group) N n)) /\
        (!t. t IN group_tuples G n
             ==> ?x. x IN group_carrier(FST M) /\ f x = c t)
        ==> group_cochain_preimage G n M f c IN
            group_carrier(FST(group_cochains G M n)) /\
            group_cochain_map G n f (group_cochain_preimage G n M f c) = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. t IN group_tuples G n
        ==> (@x. x IN group_carrier(FST(M:B group#(A->B->B))) /\
                 (f:B->C) x = (c:(num->K)->C) t) IN group_carrier(FST M) /\
            f(@x. x IN group_carrier(FST M) /\ f x = c t) = c t`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `c IN group_carrier(FST(group_cochains (G:K group)
                                (N:C group#(A->C->C)) n))` THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  STRIP_TAC THEN REWRITE_TAC[group_cochain_preimage; group_cochain_map] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN BETA_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(c:(num->K)->C) s = c t` (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[RESTRICTION_UNIQUE] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[IN]; SIMP_TAC[RESTRICTION] THEN ASM_SIMP_TAC[]]]);;

let GROUP_COCHAIN_MAP_INJECTIVE = prove
 (`!G (M:B group#(A->B->B)) n (f:B->C) a a'.
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M) /\
               f x = f y ==> x = y) /\
        a IN group_carrier(FST(group_cochains (G:K group) M n)) /\
        a' IN group_carrier(FST(group_cochains G M n)) /\
        group_cochain_map G n f a = group_cochain_map G n f a'
        ==> a = a'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  REWRITE_TAC[group_cochain_map; RESTRICTION_EXTENSION; IN_EXTENSIONAL] THEN
  STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:num->K` THEN
  ASM_CASES_TAC `(t:num->K) IN group_tuples G n` THEN ASM_SMT_TAC[]);;

let MODULE_MONOMORPHISM_GROUP_COCHAIN_MAP = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) n u.
        module_monomorphism r (M,N) u
        ==> module_monomorphism r
             (group_cochains (G:K group) M n,group_cochains G N n)
             (group_cochain_map G n u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[MODULE_HOMOMORPHISM_GROUP_COCHAIN_MAP] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COCHAIN_MAP_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC
   [`G:K group`; `M:B group#(A->B->B)`; `n:num`; `u:B->C`] THEN
  ASM_REWRITE_TAC[]);;

let SHORT_EXACT_GROUP_COCHAINS = prove
 (`!r (G:K group) (M1:B group#(A->B->B)) (M2:C group#(A->C->C))
     (M3:D group#(A->D->D)) u v n.
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> short_exact_module_sequence r
             (group_cochains G M1 n,group_cochains G M2 n,
              group_cochains G M3 n)
             (group_cochain_map G n u,group_cochain_map G n v)`,
  let lemma = prove
   (`!r G (M1:B group#(A->B->B)) (M2:C group#(A->C->C))
      (M3:D group#(A->D->D)) u v n.
          short_exact_module_sequence r (M1,M2,M3) (u,v)
          ==> (!a a'. a IN group_carrier
                            (FST(group_cochains (G:K group) M1 n)) /\
                      a' IN group_carrier(FST(group_cochains G M1 n)) /\
                      group_cochain_map G n u a = group_cochain_map G n u a'
                      ==> a = a') /\
              (!a. a IN group_carrier(FST(group_cochains G M1 n))
                   ==> group_cochain_map G n v (group_cochain_map G n u a) =
                       group_id(FST(group_cochains G M3 n))) /\
              (!b. b IN group_carrier(FST(group_cochains G M2 n)) /\
                   group_cochain_map G n v b =
                   group_id(FST(group_cochains G M3 n))
                   ==> ?a. a IN group_carrier(FST(group_cochains G M1 n)) /\
                           group_cochain_map G n u a = b) /\
              (!z. z IN group_carrier(FST(group_cochains G M3 n))
                   ==> ?b. b IN group_carrier(FST(group_cochains G M2 n)) /\
                           group_cochain_map G n v b = z)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[short_exact_module_sequence; MODULE_MONOMORPHISM_INJECTIVE;
                module_exactness; MODULE_EPIMORPHISM_SURJECTIVE] THEN
    STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_image; group_kernel; EXTENSION;
                                IN_IMAGE; IN_ELIM_THM]) THEN
    SUBGOAL_THEN
     `(!x. x IN group_carrier(FST(M1:B group#(A->B->B)))
           ==> (u:B->C) x IN group_carrier(FST(M2:C group#(A->C->C)))) /\
      (!x. x IN group_carrier(FST M1)
           ==> (v:C->D)(u x) = group_id(FST(M3:D group#(A->D->D)))) /\
      (!y. y IN group_carrier(FST M2) /\ v y = group_id(FST M3)
           ==> ?x. x IN group_carrier(FST M1) /\ u x = y) /\
      (!z. z IN group_carrier(FST M3)
           ==> ?y. y IN group_carrier(FST M2) /\ v y = z)`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                  SUBSET; FORALL_IN_IMAGE]) THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`G:K group`; `M1:B group#(A->B->B)`; `n:num`;
                     `u:B->C`; `a:(num->K)->B`; `a':(num->K)->B`]
             GROUP_COCHAIN_MAP_INJECTIVE) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `a:(num->K)->B` THEN REWRITE_TAC[IN_GROUP_COCHAINS] THEN
      STRIP_TAC THEN REWRITE_TAC[GSYM GROUP_COCHAIN_MAP_COMPOSE] THEN
      REWRITE_TAC[GROUP_COCHAINS] THEN
      REWRITE_TAC[group_cochain_map; RESTRICTION_EXTENSION; o_THM] THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `b:(num->K)->C` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!t. t IN group_tuples G n
            ==> (b:(num->K)->C) t IN
                group_carrier(FST(M2:C group#(A->C->C))) /\
                (v:C->D)(b t) = group_id(FST(M3:D group#(A->D->D)))`
      ASSUME_TAC THENL
       [UNDISCH_TAC `group_cochain_map G n (v:C->D) b =
                     group_id(FST(group_cochains (G:K group)
                                    (M3:D group#(A->D->D)) n))` THEN
        UNDISCH_TAC `b IN group_carrier(FST(group_cochains (G:K group)
                                            (M2:C group#(A->C->C)) n))` THEN
        REWRITE_TAC[IN_GROUP_COCHAINS] THEN
        REWRITE_TAC[GROUP_COCHAINS] THEN
        REWRITE_TAC[group_cochain_map; RESTRICTION_EXTENSION] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `group_cochain_preimage (G:K group) n (M1:B group#(A->B->B))
                                         (u:B->C) b` THEN
      MATCH_MP_TAC GROUP_COCHAIN_PREIMAGE THEN
      EXISTS_TAC `M2:C group#(A->C->C)` THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      X_GEN_TAC `z:(num->K)->D` THEN DISCH_TAC THEN
      EXISTS_TAC `group_cochain_preimage (G:K group) n (M2:C group#(A->C->C))
                                         (v:C->D) z` THEN
      MATCH_MP_TAC GROUP_COCHAIN_PREIMAGE THEN
      EXISTS_TAC `M3:D group#(A->D->D)` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `z IN group_carrier(FST(group_cochains (G:K group)
                                          (M3:D group#(A->D->D)) n))` THEN
      REWRITE_TAC[IN_GROUP_COCHAINS] THEN
      ASM_SMT_TAC[]]) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPECL [`G:K group`; `n:num`] o
    MATCH_MP lemma) THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (group_cochains (G:K group) (M1:B group#(A->B->B)) n,
      group_cochains G (M2:C group#(A->C->C)) n)
     (group_cochain_map G n (u:B->C)) /\
    module_homomorphism r
     (group_cochains G M2 n,group_cochains G (M3:D group#(A->D->D)) n)
     (group_cochain_map G n (v:C->D))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_COCHAIN_MAP THEN
    FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [short_exact_module_sequence]) THEN
    SIMP_TAC[module_monomorphism; module_epimorphism];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[short_exact_module_sequence; module_monomorphism;
                  module_exactness; module_epimorphism] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE I [module_homomorphism])) THEN
  REWRITE_TAC[group_monomorphism; group_epimorphism; group_homomorphism;
              group_image; group_kernel] THEN
  ASM SET_TAC[]);;

let SHORT_EXACT_COCHAIN_SEQUENCE_GROUP_COCHAINS = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
     (act2:K->C->C) (M3:D group#(A->D->D)) (act3:K->D->D) u v.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> short_exact_cochain_sequence r
             ((group_cochains G M1,group_coboundary G M1 act1),
              (group_cochains G M2,group_coboundary G M2 act2),
              (group_cochains G M3,group_coboundary G M3 act3))
             ((\n. group_cochain_map G n u),(\n. group_cochain_map G n v))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[short_exact_cochain_sequence] THEN
  ASM_SIMP_TAC[COCHAIN_COMPLEX_GROUP_COCHAINS; SHORT_EXACT_GROUP_COCHAINS;
               COCHAIN_HOMOMORPHISM_GROUP_COCHAIN_MAP]);;

(* ------------------------------------------------------------------------- *)
(* The connecting homomorphism. For a short exact sequence of G-modules      *)
(* M1 -> M2 -> M3 (u, v), a cocycle z of M3 lifts to a cochain b of M2 with  *)
(* v o b = z, and d b = u o a for a cochain a of M1, which is a cocycle, and *)
(* a coboundary when z is one.                                               *)
(* group_connecting_map G (M1,M2) (act1,act2) (u,v) n sends a class of       *)
(* H^n(M3) to the class of such an a for a representative z, both chosen by  *)
(* @ as in group_cohomology_map. It is r-linear from H^n(M3) to H^(n+1)(M1), *)
(* and the class of z goes to the class of a for every such pair a, b, so    *)
(* that the choices do not matter.                                           *)
(* ------------------------------------------------------------------------- *)

let group_connecting_map = new_definition
 `group_connecting_map (G:K group)
    (M1:B group#(A->B->B),M2:C group#(A->C->C)) (act1:K->B->B,act2:K->C->C)
    (u:B->C,v:C->D) n (x:((num->K)->D)->bool) =
        group_cohomology_class G M1 act1 (SUC n)
         (@a. a IN group_carrier(FST(group_cochains G M1 (SUC n))) /\
              ?b. b IN group_carrier(FST(group_cochains G M2 n)) /\
                  group_cochain_map G n v b = (@z. z IN x) /\
                  group_cochain_map G (SUC n) u a =
                  group_coboundary G M2 act2 n b)`;;

let COCHAIN_CONNECTING_MAP_GROUP_COCHAINS = prove
 (`!G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
     (act2:K->C->C) (u:B->C) (v:C->D) n.
        cochain_connecting_map
         ((group_cochains G M1,group_coboundary G M1 act1),
          (group_cochains G M2,group_coboundary G M2 act2))
         ((\n. group_cochain_map G n u),(\n. group_cochain_map G n v)) n =
        group_connecting_map G (M1,M2) (act1,act2) (u,v) n`,
  REWRITE_TAC[FUN_EQ_THM; cochain_connecting_map; group_connecting_map;
              COCHAIN_COHOMOLOGY_CLASS_GROUP_COCHAINS]);;

let GROUP_CONNECTING_LIFT = prove
 (`!r G (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (act2:K->C->C)
    (M3:D group#(A->D->D)) (act3:K->D->D) u v n z.
        group_module r G M2 act2 /\ group_module r G M3 act3 /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        z IN group_cocycles G M3 act3 n
        ==> ?a b. a IN group_carrier(FST(group_cochains G M1 (SUC n))) /\
                  b IN group_carrier(FST(group_cochains G M2 n)) /\
                  group_cochain_map G n v b = z /\
                  group_cochain_map G (SUC n) u a =
                  group_coboundary G M2 act2 n b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cochain_complex r
     (group_cochains G (M2:C group#(A->C->C)),
      group_coboundary G M2 (act2:K->C->C)) /\
    cochain_homomorphism r
     ((group_cochains G M2,group_coboundary G M2 act2),
      (group_cochains G (M3:D group#(A->D->D)),
       group_coboundary G M3 (act3:K->D->D)))
     (\n. group_cochain_map G n (v:C->D)) /\
    module_epimorphism r
     (group_cochains G M2 n,group_cochains G M3 n)
     ((\n. group_cochain_map G n (v:C->D)) n) /\
    module_exactness r
     (group_cochains G (M1:B group#(A->B->B)) (SUC n),
      group_cochains G M2 (SUC n),group_cochains G M3 (SUC n))
     ((\n. group_cochain_map G n (u:B->C)) (SUC n),
      (\n. group_cochain_map G n (v:C->D)) (SUC n)) /\
    z IN cochain_cocycles
          (group_cochains G M3,group_coboundary G M3 act3) n`
  MP_TAC THENL
   [ASM_SIMP_TAC[COCHAIN_COMPLEX_GROUP_COCHAINS;
                 COCHAIN_HOMOMORPHISM_GROUP_COCHAIN_MAP;
                 COCHAIN_COCYCLES_GROUP_COCHAINS] THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(SPECL [`G:K group`; `n:num`]
              (MATCH_MP SHORT_EXACT_GROUP_COCHAINS th)) THEN
      MP_TAC(SPECL [`G:K group`; `SUC n`]
              (MATCH_MP SHORT_EXACT_GROUP_COCHAINS th))) THEN
    SIMP_TAC[short_exact_module_sequence];
    DISCH_THEN(MP_TAC o MATCH_MP COCHAIN_CONNECTING_LIFT) THEN
    REWRITE_TAC[]]);;

let GROUP_CONNECTING_LIFT_COCYCLE = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
    (act2:K->C->C) u n a b.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        module_monomorphism r (M1,M2) u /\
        a IN group_carrier(FST(group_cochains G M1 (SUC n))) /\
        b IN group_carrier(FST(group_cochains G M2 n)) /\
        group_cochain_map G (SUC n) u a = group_coboundary G M2 act2 n b
        ==> a IN group_cocycles G M1 act1 (SUC n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `group_cochains (G:K group) (M1:B group#(A->B->B))`;
    `group_coboundary (G:K group) (M1:B group#(A->B->B)) (act1:K->B->B)`;
    `group_cochains (G:K group) (M2:C group#(A->C->C))`;
    `group_coboundary (G:K group) (M2:C group#(A->C->C)) (act2:K->C->C)`;
    `\n. group_cochain_map (G:K group) n (u:B->C)`; `n:num`;
    `a:(num->K)->B`; `b:(num->K)->C`]
   COCHAIN_CONNECTING_LIFT_COCYCLE) THEN
  ASM_SIMP_TAC[COCHAIN_COMPLEX_GROUP_COCHAINS;
               COCHAIN_HOMOMORPHISM_GROUP_COCHAIN_MAP;
               MODULE_MONOMORPHISM_GROUP_COCHAIN_MAP;
               COCHAIN_COCYCLES_GROUP_COCHAINS]);;

let GROUP_CONNECTING_LIFT_COBOUNDARY = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
   (act2:K->C->C)
    (M3:D group#(A->D->D)) (act3:K->D->D) u v n z a b.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        z IN group_coboundaries G M3 act3 n /\
        a IN group_carrier(FST(group_cochains G M1 (SUC n))) /\
        b IN group_carrier(FST(group_cochains G M2 n)) /\
        group_cochain_map G n v b = z /\
        group_cochain_map G (SUC n) u a = group_coboundary G M2 act2 n b
        ==> a IN group_coboundaries G M1 act1 (SUC n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`; `act1:K->B->B`;
    `M2:C group#(A->C->C)`; `act2:K->C->C`; `M3:D group#(A->D->D)`;
    `act3:K->D->D`; `u:B->C`; `v:C->D`]
   SHORT_EXACT_COCHAIN_SEQUENCE_GROUP_COCHAINS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] COCHAIN_CONNECTING_LIFT_COBOUNDARY)) THEN
  REWRITE_TAC[COCHAIN_COBOUNDARIES_GROUP_COCHAINS] THEN
  DISCH_THEN(fun th -> ASM_MESON_TAC[th]));;

let GROUP_CONNECTING_MAP = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
   (act2:K->C->C)
    (M3:D group#(A->D->D)) (act3:K->D->D) u v n.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> module_homomorphism r
             (group_cohomology G M3 act3 n,group_cohomology G M1 act1 (SUC n))
             (group_connecting_map G (M1,M2) (act1,act2) (u,v) n) /\
            !z a b. z IN group_cocycles G M3 act3 n /\
                    a IN group_carrier(FST(group_cochains G M1 (SUC n))) /\
                    b IN group_carrier(FST(group_cochains G M2 n)) /\
                    group_cochain_map G n v b = z /\
                    group_cochain_map G (SUC n) u a =
                    group_coboundary G M2 act2 n b
                    ==> group_connecting_map G (M1,M2) (act1,act2) (u,v) n
                         (group_cohomology_class G M3 act3 n z) =
                        group_cohomology_class G M1 act1 (SUC n) a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP SHORT_EXACT_COCHAIN_SEQUENCE_GROUP_COCHAINS) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o
    MATCH_MP COCHAIN_CONNECTING_MAP) THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_GROUP_COCHAINS;
              COCHAIN_CONNECTING_MAP_GROUP_COCHAINS;
              COCHAIN_COHOMOLOGY_CLASS_GROUP_COCHAINS;
              COCHAIN_COCYCLES_GROUP_COCHAINS]);;

let GROUP_CONNECTING_MAP_CLASS = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
   (act2:K->C->C)
    (M3:D group#(A->D->D)) (act3:K->D->D) u v n z a b.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        z IN group_cocycles G M3 act3 n /\
        a IN group_carrier(FST(group_cochains G M1 (SUC n))) /\
        b IN group_carrier(FST(group_cochains G M2 n)) /\
        group_cochain_map G n v b = z /\
        group_cochain_map G (SUC n) u a = group_coboundary G M2 act2 n b
        ==> group_connecting_map G (M1,M2) (act1,act2) (u,v) n
             (group_cohomology_class G M3 act3 n z) =
            group_cohomology_class G M1 act1 (SUC n) a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`; `act1:K->B->B`;
    `M2:C group#(A->C->C)`; `act2:K->C->C`; `M3:D group#(A->D->D)`;
    `act3:K->D->D`; `u:B->C`; `v:C->D`]
   SHORT_EXACT_COCHAIN_SEQUENCE_GROUP_COCHAINS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] COCHAIN_CONNECTING_MAP_CLASS)) THEN
  REWRITE_TAC[COCHAIN_CONNECTING_MAP_GROUP_COCHAINS;
              COCHAIN_COHOMOLOGY_CLASS_GROUP_COCHAINS;
              COCHAIN_COCYCLES_GROUP_COCHAINS] THEN
  DISCH_THEN(fun th -> ASM_MESON_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The long exact sequence. For a short exact sequence of G-modules          *)
(* M1 -> M2 -> M3, the sequence                                              *)
(*                                                                           *)
(*   ... -> H^n(M1) -> H^n(M2) -> H^n(M3) -> H^(n+1)(M1) -> ...              *)
(*                                                                           *)
(* of the induced maps and the connecting homomorphisms is exact, and        *)
(* H^0(M1) -> H^0(M2) is injective. The pieces, stated with module_exactness *)
(* of Algebra/modules.ml, are the exactness at H^n(M2), at H^n(M3) and at    *)
(* H^(n+1)(M1), and the injectivity in degree 0. So the connecting           *)
(* homomorphism from H^n(M3) to H^(n+1)(M1) is onto if H^(n+1)(M2) is        *)
(* trivial, and an isomorphism if H^n(M2) is trivial as well.                *)
(* ------------------------------------------------------------------------- *)

let GROUP_COHOMOLOGY_EXACTNESS_1 = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
   (act2:K->C->C)
    (M3:D group#(A->D->D)) (act3:K->D->D) u v n.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> module_exactness r
             (group_cohomology G M1 act1 n,group_cohomology G M2 act2 n,
              group_cohomology G M3 act3 n)
             (group_cohomology_map G M2 act2 n u,
              group_cohomology_map G M3 act3 n v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP SHORT_EXACT_COCHAIN_SEQUENCE_GROUP_COCHAINS) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o
    MATCH_MP COCHAIN_COHOMOLOGY_EXACTNESS_1) THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_GROUP_COCHAINS;
              COCHAIN_COHOMOLOGY_MAP_GROUP_COCHAINS]);;

let GROUP_COHOMOLOGY_EXACTNESS_2 = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
   (act2:K->C->C)
    (M3:D group#(A->D->D)) (act3:K->D->D) u v n.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> module_exactness r
             (group_cohomology G M2 act2 n,group_cohomology G M3 act3 n,
              group_cohomology G M1 act1 (SUC n))
             (group_cohomology_map G M3 act3 n v,
              group_connecting_map G (M1,M2) (act1,act2) (u,v) n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP SHORT_EXACT_COCHAIN_SEQUENCE_GROUP_COCHAINS) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o
    MATCH_MP COCHAIN_COHOMOLOGY_EXACTNESS_2) THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_GROUP_COCHAINS;
              COCHAIN_COHOMOLOGY_MAP_GROUP_COCHAINS;
              COCHAIN_CONNECTING_MAP_GROUP_COCHAINS]);;

let GROUP_COHOMOLOGY_EXACTNESS_3 = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
   (act2:K->C->C)
    (M3:D group#(A->D->D)) (act3:K->D->D) u v n.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> module_exactness r
             (group_cohomology G M3 act3 n,group_cohomology G M1 act1 (SUC n),
              group_cohomology G M2 act2 (SUC n))
             (group_connecting_map G (M1,M2) (act1,act2) (u,v) n,
              group_cohomology_map G M2 act2 (SUC n) u)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP SHORT_EXACT_COCHAIN_SEQUENCE_GROUP_COCHAINS) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o
    MATCH_MP COCHAIN_COHOMOLOGY_EXACTNESS_3) THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_GROUP_COCHAINS;
              COCHAIN_COHOMOLOGY_MAP_GROUP_COCHAINS;
              COCHAIN_CONNECTING_MAP_GROUP_COCHAINS]);;

let MODULE_MONOMORPHISM_GROUP_COHOMOLOGY_MAP_0 = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
    (act2:K->C->C) u.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        module_monomorphism r (M1,M2) u
        ==> module_monomorphism r
             (group_cohomology G M1 act1 0,group_cohomology G M2 act2 0)
             (group_cohomology_map G M2 act2 0 u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(group_cochains (G:K group) (M1:B group#(A->B->B)),
      group_coboundary G M1 (act1:K->B->B))`;
    `(group_cochains (G:K group) (M2:C group#(A->C->C)),
      group_coboundary G M2 (act2:K->C->C))`;
    `\n. group_cochain_map (G:K group) n (u:B->C)`]
   MODULE_MONOMORPHISM_COCHAIN_COHOMOLOGY_MAP_0) THEN
  ASM_SIMP_TAC[COCHAIN_COMPLEX_GROUP_COCHAINS;
               COCHAIN_HOMOMORPHISM_GROUP_COCHAIN_MAP;
               MODULE_MONOMORPHISM_GROUP_COCHAIN_MAP;
               COCHAIN_COHOMOLOGY_GROUP_COCHAINS;
               COCHAIN_COHOMOLOGY_MAP_GROUP_COCHAINS]);;

let GROUP_COHOMOLOGY_LONG_EXACT_SEQUENCE = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
   (act2:K->C->C)
    (M3:D group#(A->D->D)) (act3:K->D->D) u v.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> (!n. module_exactness r
                  (group_cohomology G M1 act1 n,group_cohomology G M2 act2 n,
                   group_cohomology G M3 act3 n)
                  (group_cohomology_map G M2 act2 n u,
                   group_cohomology_map G M3 act3 n v)) /\
            (!n. module_exactness r
                  (group_cohomology G M2 act2 n,group_cohomology G M3 act3 n,
                   group_cohomology G M1 act1 (SUC n))
                  (group_cohomology_map G M3 act3 n v,
                   group_connecting_map G (M1,M2) (act1,act2) (u,v) n)) /\
            (!n. module_exactness r
                  (group_cohomology G M3 act3 n,
                   group_cohomology G M1 act1 (SUC n),
                   group_cohomology G M2 act2 (SUC n))
                  (group_connecting_map G (M1,M2) (act1,act2) (u,v) n,
                   group_cohomology_map G M2 act2 (SUC n) u)) /\
            module_monomorphism r
             (group_cohomology G M1 act1 0,group_cohomology G M2 act2 0)
             (group_cohomology_map G M2 act2 0 u)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP SHORT_EXACT_COCHAIN_SEQUENCE_GROUP_COCHAINS) THEN
  DISCH_THEN(MP_TAC o MATCH_MP COCHAIN_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_GROUP_COCHAINS;
              COCHAIN_COHOMOLOGY_MAP_GROUP_COCHAINS;
              COCHAIN_CONNECTING_MAP_GROUP_COCHAINS]);;

(* In degree 0 the long exact sequence says: if H^1(G,M1) is trivial, every  *)
(* invariant of M3 is the image of an invariant of M2.                       *)
let GROUP_INVARIANTS_SHORT_EXACT_SURJECTIVE = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
    (act2:K->C->C) (M3:D group#(A->D->D)) (act3:K->D->D) u v y.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        trivial_group(FST(group_cohomology G M1 act1 1)) /\
        y IN group_invariants G M3 act3
        ==> ?x. x IN group_invariants G M2 act2 /\ v x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `u:B->C`; `v:C->D`;
                 `0`] GROUP_COHOMOLOGY_EXACTNESS_2) THEN
  ASM_REWRITE_TAC[module_exactness; group_image; group_kernel; GSYM ONE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) MP_TAC)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [trivial_group]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M3:D group#(A->D->D)`;
                 `act3:K->D->D`] GROUP_COHOMOLOGY_0_EXPLICIT) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                 `act2:K->C->C`] GROUP_COHOMOLOGY_0_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `{\t:num->K. (y:D)}`) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; IN_SING] THEN
  MATCH_MP_TAC(TAUT
   `(r2' ==> r2) /\ r1 /\ (l ==> c)
    ==> (l <=> r1 /\ r2) ==> r2' ==> c`) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `y:D` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `y:D` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((num->K)->C)->bool` (CONJUNCTS_THEN2 MP_TAC
   (X_CHOOSE_THEN `x:C` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                 `act2:K->C->C`; `M3:D group#(A->D->D)`; `act3:K->D->D`;
                 `v:C->D`; `x:C`] GROUP_COHOMOLOGY_MAP_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SET_RULE `{a:A} = {b} <=> a = b`; FUN_EQ_THM] THEN
  DISCH_TAC THEN EXISTS_TAC `x:C` THEN ASM_REWRITE_TAC[]);;

let MODULE_EPIMORPHISM_GROUP_CONNECTING_MAP = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
    (act2:K->C->C) (M3:D group#(A->D->D)) (act3:K->D->D) u v n.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        trivial_group(FST(group_cohomology G M2 act2 (SUC n)))
        ==> module_epimorphism r
             (group_cohomology G M3 act3 n,group_cohomology G M1 act1 (SUC n))
             (group_connecting_map G (M1,M2) (act1,act2) (u,v) n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `u:B->C`; `v:C->D`;
                 `n:num`] GROUP_COHOMOLOGY_EXACTNESS_3) THEN
  ASM_REWRITE_TAC[module_exactness; MODULE_EPIMORPHISM_SURJECTIVE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[group_image; group_kernel] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `x:((num->K)->B)->bool` THEN EQ_TAC THEN SIMP_TAC[] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:((num->K)->B)->bool` o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) =
      `group_cohomology_map G (M2:C group#(A->C->C)) (act2:K->C->C)
                            (SUC n) (u:B->C)`)) THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GEN_REWRITE_RULE I [trivial_group] th])
  THEN ASM_REWRITE_TAC[IN_SING]);;

let MODULE_ISOMORPHISM_GROUP_CONNECTING_MAP = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
    (act2:K->C->C) (M3:D group#(A->D->D)) (act3:K->D->D) u v n.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        trivial_group(FST(group_cohomology G M2 act2 n)) /\
        trivial_group(FST(group_cohomology G M2 act2 (SUC n)))
        ==> module_isomorphism r
             (group_cohomology G M3 act3 n,group_cohomology G M1 act1 (SUC n))
             (group_connecting_map G (M1,M2) (act1,act2) (u,v) n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `u:B->C`; `v:C->D`;
                 `n:num`] MODULE_EPIMORPHISM_GROUP_CONNECTING_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `u:B->C`; `v:C->D`;
                 `n:num`] GROUP_COHOMOLOGY_EXACTNESS_2) THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM;
               MODULE_GROUP_COHOMOLOGY] THEN
  ASM_REWRITE_TAC[module_exactness;
                  REWRITE_RULE[group_image] MODULE_EPIMORPHISM;
                  module_homomorphism] THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM GROUP_MONOMORPHISM_EPIMORPHISM; group_epimorphism] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`group_cohomology_map G (M3:D group#(A->D->D)) (act3:K->D->D) n
                          (v:C->D)`;
    `group_connecting_map G (M1:B group#(A->B->B),M2:C group#(A->C->C))
                          (act1:K->B->B,act2:K->C->C) (u:B->C,v:C->D) n`;
    `FST(group_cohomology G (M2:C group#(A->C->C)) (act2:K->C->C) n)`;
    `FST(group_cohomology G (M3:D group#(A->D->D)) (act3:K->D->D) n)`;
    `FST(group_cohomology G (M1:B group#(A->B->B)) (act1:K->B->B) (SUC n))`]
   GROUP_EXACTNESS_MONOMORPHISM) THEN
  ASM_SIMP_TAC[group_exactness]);;

(* ------------------------------------------------------------------------- *)
(* Functoriality in the group. A compatible pair is a group homomorphism p   *)
(* from G' to G with an r-linear map f from M to N such that                 *)
(* f(act (p g') x) = act' g' (f x). It acts on cochains by                   *)
(* c |-> f o c o (p o -) (group_compatible_cochain_map), r-linearly and      *)
(* commuting with d, so it maps cocycles to cocycles and coboundaries to     *)
(* coboundaries. The induced map group_compatible_cohomology_map from        *)
(* H^n(G,M) to H^n(G',N), which may change the types of the group and of the *)
(* module, is r-linear and takes the class of c to the class of its image.   *)
(* With p the identity it is group_cohomology_map; the identity pair induces *)
(* the identity, composites of pairs induce composites, mutually inverse     *)
(* pairs induce mutually inverse isomorphisms, and the zero map of modules   *)
(* induces the zero map. The map depends only on the values of p on G' and   *)
(* of f on the carrier of M; and the cocycles, the coboundaries, the         *)
(* cohomology and the induced maps depend on the action only through its     *)
(* values on the group and on the carrier of the module. The connecting      *)
(* homomorphism is natural: a map of short exact sequences over p, by module *)
(* maps that are compatible with p and commute with the maps of the          *)
(* sequences, commutes with the connecting homomorphisms.                    *)
(* ------------------------------------------------------------------------- *)

let group_compatible_cochain_map = new_definition
 `group_compatible_cochain_map (G':L group) n (p:L->K) (f:B->C)
                               (c:(num->K)->B) =
        RESTRICTION (group_tuples G' n) (\t. f(c(p o t)))`;;

let GROUP_COMPATIBLE_COCHAIN_MAP_IN_GROUP_COCHAINS = prove
 (`!G' G (M:B group#(A->B->B)) (N:C group#(A->C->C)) n (p:L->K) f c.
        group_homomorphism (G',G) p /\
        (!x. x IN group_carrier(FST M) ==> f x IN group_carrier(FST N)) /\
        c IN group_carrier(FST(group_cochains G M n))
        ==> group_compatible_cochain_map G' n p f c IN
            group_carrier(FST(group_cochains G' N n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `c IN group_carrier(FST(group_cochains (G:K group)
                                       (M:B group#(A->B->B)) n))` THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  STRIP_TAC THEN REWRITE_TAC[group_compatible_cochain_map] THEN
  MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN BETA_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[GROUP_TUPLES_COMPOSE];
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[]]);;

let GROUP_COBOUNDARY_COMPATIBLE_COCHAIN_MAP = prove
 (`!r G' G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':L->C->C) (p:L->K) f n c.
        group_module r G M act /\ group_module r G' N act' /\
        group_homomorphism (G',G) p /\ module_homomorphism r (M,N) f /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> f(act (p g) x) = act' g (f x)) /\
        c IN group_carrier(FST(group_cochains G M n))
        ==> group_coboundary G' N act' n
             (group_compatible_cochain_map G' n p f c) =
            group_compatible_cochain_map G' (SUC n) p f
             (group_coboundary G M act n c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP (ASSUME
   `group_module (r:A ring) (G':L group) (N:C group#(A->C->C))
                 (act':L->C->C)`)) THEN
  MP_TAC(MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP (ASSUME
   `group_module (r:A ring) (G:K group) (M:B group#(A->B->B))
                 (act:K->B->B)`)) THEN
  STRIP_ASSUME_TAC(MATCH_MP GROUP_MODULE_ACTION (ASSUME
   `group_module (r:A ring) (G:K group) (M:B group#(A->B->B))
                 (act:K->B->B)`)) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism (FST(M:B group#(A->B->B)),FST(N:C group#(A->C->C)))
                       (f:B->C)`
  ASSUME_TAC THENL [ASM_SMT_TAC[module_homomorphism]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GROUP_COCHAINS]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  REWRITE_TAC[group_coboundary; group_compatible_cochain_map;
              RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->L` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_TUPLES_SUC]) THEN
  SUBGOAL_THEN `(p:L->K) o t IN group_tuples G (SUC n)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_TUPLES_COMPOSE]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_TUPLES_SUC] o
    check (fun th -> concl th = `(p:L->K) o t IN group_tuples G (SUC n)`)) THEN
  SUBGOAL_THEN
   `!k. k <= n
        ==> (c:(num->K)->B)((p:L->K) o group_tuple_merge G' k t) =
            c(group_tuple_merge G k (p o t))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_TUPLE_MERGE_COMPOSE THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`FST(M:B group#(A->B->B))`; `FST(N:C group#(A->C->C))`; `n:num`;
    `f:B->C`;
    `\k. (c:(num->K)->B)(group_tuple_merge (G:K group) k ((p:L->K) o t))`]
   ABELIAN_GROUP_SUM_SIGNED_HOMOMORPHIC_IMAGE)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_THM]) THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_TUPLE_MERGE_IN_GROUP_TUPLES; GROUP_SUM;
               o_THM; o_ASSOC] THEN
  DISCH_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  REWRITE_TAC[IN_NUMSEG; LE_0] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_GROUP_COMPATIBLE_COCHAIN_MAP = prove
 (`!r G' G (M:B group#(A->B->B)) (N:C group#(A->C->C)) n (p:L->K) f.
        group_homomorphism (G',G) p /\ module_homomorphism r (M,N) f
        ==> module_homomorphism r
             (group_cochains G M n,group_cochains G' N n)
             (group_compatible_cochain_map G' n p f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE
   [module_homomorphism; group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
   check (fun th -> concl th =
     `module_homomorphism r (M:B group#(A->B->B),N:C group#(A->C->C)) f`)) THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; GSYM CONJ_ASSOC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_COMPATIBLE_COCHAIN_MAP_IN_GROUP_COCHAINS THEN
    MAP_EVERY EXISTS_TAC [`G:K group`; `M:B group#(A->B->B)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G':L group`; `N:C group#(A->C->C)`; `n:num`]
                GROUP_COCHAINS) THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `n:num`]
                GROUP_COCHAINS) THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; group_compatible_cochain_map;
                  RESTRICTION_EXTENSION] THEN
  MP_TAC(SPECL [`G':L group`; `G:K group`; `p:L->K`; `n:num`]
                GROUP_TUPLES_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION]);;

let COCHAIN_HOMOMORPHISM_GROUP_COMPATIBLE_COCHAIN_MAP = prove
 (`!r G' G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':L->C->C) (p:L->K) f.
        group_module r G M act /\ group_module r G' N act' /\
        group_homomorphism (G',G) p /\ module_homomorphism r (M,N) f /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> f(act (p g) x) = act' g (f x))
        ==> cochain_homomorphism r
             ((group_cochains G M,group_coboundary G M act),
              (group_cochains G' N,group_coboundary G' N act'))
             (\n. group_compatible_cochain_map G' n p f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cochain_homomorphism] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_COMPATIBLE_COCHAIN_MAP THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_COBOUNDARY_COMPATIBLE_COCHAIN_MAP THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]]);;

let GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES = prove
 (`!r G' G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':L->C->C) (p:L->K) f n c.
        group_module r G M act /\ group_module r G' N act' /\
        group_homomorphism (G',G) p /\ module_homomorphism r (M,N) f /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> f(act (p g) x) = act' g (f x)) /\
        c IN group_cocycles G M act n
        ==> group_compatible_cochain_map G' n p f c IN
            group_cocycles G' N act' n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G':L group`; `G:K group`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `N:C group#(A->C->C)`; `act':L->C->C`; `p:L->K`; `f:B->C`]
         COCHAIN_HOMOMORPHISM_GROUP_COMPATIBLE_COCHAIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] COCHAIN_HOMOMORPHISM_COCYCLES)) THEN
  REWRITE_TAC[COCHAIN_COCYCLES_GROUP_COCHAINS] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let GROUP_COMPATIBLE_COCHAIN_MAP_COBOUNDARIES = prove
 (`!r G' G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':L->C->C) (p:L->K) f n c.
        group_module r G M act /\ group_module r G' N act' /\
        group_homomorphism (G',G) p /\ module_homomorphism r (M,N) f /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> f(act (p g) x) = act' g (f x)) /\
        c IN group_coboundaries G M act n
        ==> group_compatible_cochain_map G' n p f c IN
            group_coboundaries G' N act' n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G':L group`; `G:K group`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `N:C group#(A->C->C)`; `act':L->C->C`; `p:L->K`; `f:B->C`]
         COCHAIN_HOMOMORPHISM_GROUP_COMPATIBLE_COCHAIN_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] COCHAIN_HOMOMORPHISM_COBOUNDARIES)) THEN
  REWRITE_TAC[COCHAIN_COBOUNDARIES_GROUP_COCHAINS] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let group_compatible_cohomology_map = new_definition
 `group_compatible_cohomology_map (G':L group) (N:C group#(A->C->C))
                                  (act':L->C->C) n (p:L->K) (f:B->C)
                                  (x:((num->K)->B)->bool) =
        group_cohomology_class G' N act' n
         (group_compatible_cochain_map G' n p f (@c. c IN x))`;;

let COCHAIN_COHOMOLOGY_MAP_GROUP_COMPATIBLE_COCHAIN_MAP = prove
 (`!(G':L group) (N:C group#(A->C->C)) (act':L->C->C) n (p:L->K) (f:B->C).
        cochain_cohomology_map
         (group_cochains G' N,group_coboundary G' N act') n
         (\n. group_compatible_cochain_map G' n p f) =
        group_compatible_cohomology_map G' N act' n p f`,
  REWRITE_TAC[FUN_EQ_THM; cochain_cohomology_map;
              group_compatible_cohomology_map;
              COCHAIN_COHOMOLOGY_CLASS_GROUP_COCHAINS]);;

let GROUP_COMPATIBLE_COHOMOLOGY_MAP = prove
 (`!r G' G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':L->C->C) (p:L->K) f n.
        group_module r G M act /\ group_module r G' N act' /\
        group_homomorphism (G',G) p /\ module_homomorphism r (M,N) f /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> f(act (p g) x) = act' g (f x))
        ==> module_homomorphism r
             (group_cohomology G M act n,group_cohomology G' N act' n)
             (group_compatible_cohomology_map G' N act' n p f) /\
            !c. c IN group_cocycles G M act n
                ==> group_compatible_cohomology_map G' N act' n p f
                     (group_cohomology_class G M act n c) =
                    group_cohomology_class G' N act' n
                     (group_compatible_cochain_map G' n p f c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cochain_complex r
     (group_cochains G (M:B group#(A->B->B)),
      group_coboundary G M (act:K->B->B)) /\
    cochain_complex r
     (group_cochains G' (N:C group#(A->C->C)),
      group_coboundary G' N (act':L->C->C)) /\
    cochain_homomorphism r
     ((group_cochains G M,group_coboundary G M act),
      (group_cochains G' N,group_coboundary G' N act'))
     (\n. group_compatible_cochain_map G' n (p:L->K) (f:B->C))`
  MP_TAC THENL
   [ASM_SIMP_TAC[COCHAIN_COMPLEX_GROUP_COCHAINS] THEN
    MATCH_MP_TAC COCHAIN_HOMOMORPHISM_GROUP_COMPATIBLE_COCHAIN_MAP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o MATCH_MP COCHAIN_COHOMOLOGY_MAP) THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_GROUP_COCHAINS;
              COCHAIN_COHOMOLOGY_MAP_GROUP_COMPATIBLE_COCHAIN_MAP;
              COCHAIN_COHOMOLOGY_CLASS_GROUP_COCHAINS;
              COCHAIN_COCYCLES_GROUP_COCHAINS]);;

let GROUP_COCHAIN_MAP_AS_COMPATIBLE = prove
 (`!(G:K group) n (f:B->C).
        group_cochain_map G n f = group_compatible_cochain_map G n (\x. x) f`,
  REWRITE_TAC[FUN_EQ_THM; group_compatible_cochain_map; group_cochain_map] THEN
  REWRITE_TAC[o_DEF; ETA_AX]);;

let GROUP_COHOMOLOGY_MAP_AS_COMPATIBLE = prove
 (`!(G:K group) (N:C group#(A->C->C)) (act':K->C->C) n (f:B->C).
        group_cohomology_map G N act' n f =
        group_compatible_cohomology_map G N act' n (\x. x) f`,
  REWRITE_TAC[FUN_EQ_THM; group_compatible_cohomology_map;
              group_cohomology_map; GSYM GROUP_COCHAIN_MAP_AS_COMPATIBLE]);;

let GROUP_COMPATIBLE_COHOMOLOGY_MAP_ID = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n x.
        group_module r G M act /\
        x IN group_carrier(FST(group_cohomology G M act n))
        ==> group_compatible_cohomology_map G M act n (\x. x) (\y. y) x = x`,
  REWRITE_TAC[GSYM GROUP_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COHOMOLOGY_MAP_ID THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]);;

let GROUP_COMPATIBLE_COCHAIN_MAP_COMPOSE = prove
 (`!G3 G2 (p1:L->K) (p2:J->L) (f1:B->C) (f2:C->D) n c.
        group_homomorphism (G3,G2) p2
        ==> group_compatible_cochain_map G3 n (p1 o p2) (f2 o f1) c =
            group_compatible_cochain_map G3 n p2 f2
             (group_compatible_cochain_map G2 n p1 f1 c)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_compatible_cochain_map; RESTRICTION_EXTENSION; o_THM] THEN
  X_GEN_TAC `t:num->J` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G3:J group`; `G2:L group`; `p2:J->L`; `n:num`; `t:num->J`]
         GROUP_TUPLES_COMPOSE) THEN
  ASM_SIMP_TAC[RESTRICTION; o_ASSOC]);;

let GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE = prove
 (`!r (G1:K group) (M1:B group#(A->B->B)) (act1:K->B->B)
    (G2:L group) (M2:C group#(A->C->C)) (act2:L->C->C)
    (G3:J group) (M3:D group#(A->D->D)) (act3:J->D->D) p1 f1 p2 f2 n x.
        group_module r G1 M1 act1 /\ group_module r G2 M2 act2 /\
        group_module r G3 M3 act3 /\
        group_homomorphism (G2,G1) p1 /\ module_homomorphism r (M1,M2) f1 /\
        (!g x. g IN group_carrier G2 /\ x IN group_carrier(FST M1)
               ==> f1(act1 (p1 g) x) = act2 g (f1 x)) /\
        group_homomorphism (G3,G2) p2 /\ module_homomorphism r (M2,M3) f2 /\
        (!g y. g IN group_carrier G3 /\ y IN group_carrier(FST M2)
               ==> f2(act2 (p2 g) y) = act3 g (f2 y)) /\
        x IN group_carrier(FST(group_cohomology G1 M1 act1 n))
        ==> group_compatible_cohomology_map G3 M3 act3 n
             (p1 o p2) (f2 o f1) x =
            group_compatible_cohomology_map G3 M3 act3 n p2 f2
             (group_compatible_cohomology_map G2 M2 act2 n p1 f1 x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cochain_complex r
     (group_cochains G1 (M1:B group#(A->B->B)),
      group_coboundary G1 M1 (act1:K->B->B)) /\
    cochain_complex r
     (group_cochains G2 (M2:C group#(A->C->C)),
      group_coboundary G2 M2 (act2:L->C->C)) /\
    cochain_complex r
     (group_cochains G3 (M3:D group#(A->D->D)),
      group_coboundary G3 M3 (act3:J->D->D)) /\
    cochain_homomorphism r
     ((group_cochains G1 M1,group_coboundary G1 M1 act1),
      (group_cochains G2 M2,group_coboundary G2 M2 act2))
     (\n. group_compatible_cochain_map G2 n (p1:L->K) (f1:B->C)) /\
    cochain_homomorphism r
     ((group_cochains G2 M2,group_coboundary G2 M2 act2),
      (group_cochains G3 M3,group_coboundary G3 M3 act3))
     (\n. group_compatible_cochain_map G3 n (p2:J->L) (f2:C->D)) /\
    x IN group_carrier
          (FST(cochain_cohomology
                (group_cochains G1 M1,group_coboundary G1 M1 act1) n))`
  MP_TAC THENL
   [ASM_SIMP_TAC[COCHAIN_COMPLEX_GROUP_COCHAINS;
                 COCHAIN_COHOMOLOGY_GROUP_COCHAINS] THEN
    CONJ_TAC THEN
    MATCH_MP_TAC COCHAIN_HOMOMORPHISM_GROUP_COMPATIBLE_COCHAIN_MAP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COCHAIN_COHOMOLOGY_MAP_COMPOSE) THEN
  REWRITE_TAC[COCHAIN_COHOMOLOGY_MAP_GROUP_COMPATIBLE_COCHAIN_MAP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM COCHAIN_COHOMOLOGY_MAP_GROUP_COMPATIBLE_COCHAIN_MAP] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[FUN_EQ_THM; o_THM; GROUP_COMPATIBLE_COCHAIN_MAP_COMPOSE]);;

let GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ = prove
 (`!r G' G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':L->C->C) (p:L->K) p' f f' n x.
        group_module r G M act /\ group_homomorphism (G',G) p /\
        (!g. g IN group_carrier G' ==> p g = p' g) /\
        (!y. y IN group_carrier(FST M) ==> f y = f' y) /\
        x IN group_carrier(FST(group_cohomology G M act n))
        ==> group_compatible_cohomology_map G' N act' n p f x =
            group_compatible_cohomology_map G' N act' n p' f' x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM COCHAIN_COHOMOLOGY_MAP_GROUP_COMPATIBLE_COCHAIN_MAP] THEN
  MATCH_MP_TAC COCHAIN_COHOMOLOGY_MAP_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `(group_cochains G (M:B group#(A->B->B)),
      group_coboundary G M (act:K->B->B))`] THEN
  ASM_SIMP_TAC[COCHAIN_COMPLEX_GROUP_COCHAINS;
               COCHAIN_COHOMOLOGY_GROUP_COCHAINS;
               COCHAIN_COCYCLES_GROUP_COCHAINS] THEN
  REWRITE_TAC[group_compatible_cochain_map; RESTRICTION_EXTENSION;
              group_cocycles; group_kernel; IN_ELIM_THM;
              IN_GROUP_COCHAINS] THEN
  X_GEN_TAC `c:(num->K)->B` THEN STRIP_TAC THEN
  X_GEN_TAC `t:num->L` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(c:(num->K)->B) ((p':L->K) o (t:num->L)) = c((p:L->K) o t)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[o_THM] THEN
    ASM_MESON_TAC[IN_GROUP_TUPLES];
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[GROUP_TUPLES_COMPOSE]]);;

let MODULE_ISOMORPHISMS_GROUP_COMPATIBLE_COHOMOLOGY_MAP = prove
 (`!r G G' (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':L->C->C) (p:L->K) p' f f' n.
        group_module r G M act /\ group_module r G' N act' /\
        group_homomorphism (G',G) p /\ group_homomorphism (G,G') p' /\
        (!x. x IN group_carrier G ==> p(p' x) = x) /\
        (!y. y IN group_carrier G' ==> p'(p y) = y) /\
        module_homomorphism r (M,N) f /\ module_homomorphism r (N,M) f' /\
        (!x. x IN group_carrier(FST M) ==> f'(f x) = x) /\
        (!y. y IN group_carrier(FST N) ==> f(f' y) = y) /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> f(act (p g) x) = act' g (f x))
        ==> module_isomorphisms r
             (group_cohomology G M act n,group_cohomology G' N act' n)
             (group_compatible_cohomology_map G' N act' n p f,
              group_compatible_cohomology_map G M act n p' f')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act:K->B->B`)) THEN
  SUBGOAL_THEN
   `!h y. h IN group_carrier G /\ y IN group_carrier(FST(N:C group#(A->C->C)))
          ==> (f':C->B)((act':L->C->C) ((p':K->L) h) y) =
              (act:K->B->B) h (f' y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(p':K->L) h`; `(f':C->B) y`] o
      check (fun th -> is_forall(concl th) &&
                       length(fst(strip_forall(concl th))) = 2 &&
                       can (find_term ((=) `act':L->C->C`)) (concl th))) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `group_homomorphism (G,G') (p':K->L)` THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
          check (fun th -> concl th =
            `module_homomorphism r (N:C group#(A->C->C),M:B group#(A->B->B))
               (f':C->B)`)) THEN
        ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      concl th = `!x. x IN group_carrier(FST(M:B group#(A->B->B)))
                      ==> (f':C->B)((f:B->C) x) = x`)) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> concl th =
        `module_homomorphism r (N:C group#(A->C->C),M:B group#(A->B->B))
           (f':C->B)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G':L group`; `G:K group`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `N:C group#(A->C->C)`; `act':L->C->C`; `p:L->K`; `f:B->C`;
                 `n:num`] GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `G':L group`;
                 `N:C group#(A->C->C)`; `act':L->C->C`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `p':K->L`; `f':C->B`;
                 `n:num`] GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[module_isomorphisms] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `G':L group`; `N:C group#(A->C->C)`; `act':L->C->C`;
      `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `p:L->K`; `f:B->C`; `p':K->L`; `f':C->B`; `n:num`;
      `x:((num->K)->B)->bool`] GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `G:K group`; `M:B group#(A->B->B)`;
      `act:K->B->B`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `\x:K. x`; `(p:L->K) o (p':K->L)`; `\y:B. y`; `(f':C->B) o (f:B->C)`;
      `n:num`; `x:((num->K)->B)->bool`]
     GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ID; o_THM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_COMPATIBLE_COHOMOLOGY_MAP_ID THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:((num->L)->C)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G':L group`; `N:C group#(A->C->C)`; `act':L->C->C`;
      `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `G':L group`; `N:C group#(A->C->C)`; `act':L->C->C`;
      `p':K->L`; `f':C->B`; `p:L->K`; `f:B->C`; `n:num`;
      `y:((num->L)->C)->bool`] GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G':L group`; `G':L group`; `N:C group#(A->C->C)`;
      `act':L->C->C`; `N:C group#(A->C->C)`; `act':L->C->C`;
      `\x:L. x`; `(p':K->L) o (p:L->K)`; `\y:C. y`; `(f:B->C) o (f':C->B)`;
      `n:num`; `y:((num->L)->C)->bool`]
     GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ID; o_THM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_COMPATIBLE_COHOMOLOGY_MAP_ID THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]]);;

let GROUP_COMPATIBLE_COHOMOLOGY_MAP_CONST_ID = prove
 (`!r G' (N:C group#(A->C->C)) (act':L->C->C) n (p:L->K)
   (x:((num->K)->B)->bool).
        group_module r G' N act'
        ==> group_compatible_cohomology_map G' N act' n p
          (\y:B. group_id(FST N)) x =
            group_id(FST(group_cohomology G' N act' n))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`n:num`; `x:((num->K)->B)->bool`] o
    MATCH_MP COCHAIN_COHOMOLOGY_MAP_ZERO o
    MATCH_MP COCHAIN_COMPLEX_GROUP_COCHAINS) THEN
  REWRITE_TAC[FST; COCHAIN_COHOMOLOGY_GROUP_COCHAINS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM COCHAIN_COHOMOLOGY_MAP_GROUP_COMPATIBLE_COCHAIN_MAP] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; group_compatible_cochain_map; GROUP_COCHAINS]);;

let GROUP_COHOMOLOGY_ACTION_EQ = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) act' n.
     (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
            ==> act g x = act' g x)
     ==> group_cocycles G M act n = group_cocycles G M act' n /\
         group_coboundaries G M act n = group_coboundaries G M act' n /\
         group_cohomology G M act n = group_cohomology G M act' n /\
         group_cohomology_class G M act n =
         group_cohomology_class G M act' n /\
         (!(p:K->L) (f:C->B).
            group_compatible_cohomology_map G M act n p f =
            group_compatible_cohomology_map G M act' n p f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!m f. f IN group_carrier(FST(group_cochains G (M:B group#(A->B->B)) m))
          ==> group_coboundary G M (act:K->B->B) m f =
              group_coboundary G M act' m f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[group_coboundary; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(t:num->K) IN group_tuples G (SUC m)` THEN
      REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
      MATCH_MP_TAC GROUP_COCHAINS_VALUE THEN
      MAP_EVERY EXISTS_TAC [`G:K group`; `m:num`] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(t:num->K) IN group_tuples G (SUC m)` THEN
      REWRITE_TAC[IN_GROUP_TUPLES; o_THM] THEN
      MESON_TAC[ARITH_RULE `!i n. i < n ==> SUC i < SUC n`]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `a /\ b /\ (a /\ b ==> c /\ d /\ e) ==> a /\ b /\ c /\ d /\ e`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_cocycles; group_kernel; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `f:(num->K)->B` THEN
    ASM_CASES_TAC
     `(f:(num->K)->B) IN
      group_carrier(FST(group_cochains G (M:B group#(A->B->B)) n))` THEN
    ASM_SIMP_TAC[];
    STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
    REWRITE_TAC[group_coboundaries; group_image] THEN
    MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[];
    STRIP_TAC THEN
    ASM_REWRITE_TAC[group_cohomology; FUN_EQ_THM; group_cohomology_class;
                    group_compatible_cohomology_map]]);;

let GROUP_COMPATIBLE_COCHAIN_MAP_SQUARE = prove
 (`!G' G (p:L->K) (f:B->C) (f':D->E) (w:B->D) (w':C->E) n c s.
        group_homomorphism (G',G) p /\
        (!t. t IN group_tuples G n ==> c t IN s) /\
        (!x. x IN s ==> f'(w x) = w'(f x))
        ==> group_cochain_map G' n w'
              (group_compatible_cochain_map G' n p f c) =
            group_compatible_cochain_map G' n p f'
              (group_cochain_map G n w c)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_cochain_map; group_compatible_cochain_map;
              RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->L` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(p:L->K) o t IN group_tuples G n` ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_TUPLES_COMPOSE]; ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let NATURALITY_GROUP_CONNECTING_MAP = prove
 (`!r G G' (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
    (act2:K->C->C) (M3:D group#(A->D->D)) (act3:K->D->D)
    (N1:E group#(A->E->E)) (bct1:L->E->E) (N2:F group#(A->F->F))
    (bct2:L->F->F) (N3:H group#(A->H->H)) (bct3:L->H->H)
    u v u' v' (p:L->K) f1 f2 f3 n y.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        group_module r G' N1 bct1 /\ group_module r G' N2 bct2 /\
        group_module r G' N3 bct3 /\
        group_module_homomorphism r G' (N1,N2) (bct1,bct2) u' /\
        group_module_homomorphism r G' (N2,N3) (bct2,bct3) v' /\
        short_exact_module_sequence r (N1,N2,N3) (u',v') /\
        group_homomorphism (G',G) p /\
        module_homomorphism r (M1,N1) f1 /\
        module_homomorphism r (M2,N2) f2 /\
        module_homomorphism r (M3,N3) f3 /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M1)
               ==> f1(act1 (p g) x) = bct1 g (f1 x)) /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M2)
               ==> f2(act2 (p g) x) = bct2 g (f2 x)) /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M3)
               ==> f3(act3 (p g) x) = bct3 g (f3 x)) /\
        (!x. x IN group_carrier(FST M1) ==> f2(u x) = u'(f1 x)) /\
        (!x. x IN group_carrier(FST M2) ==> f3(v x) = v'(f2 x)) /\
        y IN group_carrier(FST(group_cohomology G M3 act3 n))
        ==> group_connecting_map G' (N1,N2) (bct1,bct2) (u',v') n
              (group_compatible_cohomology_map G' N3 bct3 n p f3 y) =
            group_compatible_cohomology_map G' N1 bct1 (SUC n) p f1
              (group_connecting_map G (M1,M2) (act1,act2) (u,v) n y)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM COCHAIN_CONNECTING_MAP_GROUP_COCHAINS;
              GSYM COCHAIN_COHOMOLOGY_MAP_GROUP_COMPATIBLE_COCHAIN_MAP] THEN
  MATCH_MP_TAC NATURALITY_COCHAIN_CONNECTING_MAP THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `(group_cochains G (M3:D group#(A->D->D)),
      group_coboundary G M3 (act3:K->D->D))`;
    `\n. group_compatible_cochain_map G' n (p:L->K) (f2:C->F)`] THEN
  ASM_SIMP_TAC[SHORT_EXACT_COCHAIN_SEQUENCE_GROUP_COCHAINS;
               COCHAIN_HOMOMORPHISM_GROUP_COMPATIBLE_COCHAIN_MAP;
               COCHAIN_COHOMOLOGY_GROUP_COCHAINS; FST] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC GROUP_COMPATIBLE_COCHAIN_MAP_SQUARE THENL
   [EXISTS_TAC `group_carrier(FST(M1:B group#(A->B->B)))`;
    EXISTS_TAC `group_carrier(FST(M2:C group#(A->C->C)))`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GROUP_COCHAINS]) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restriction. A G-module is a module for every subgroup                    *)
(* subgroup_generated G h, and group_cohomology_restriction G h M act n is   *)
(* the map of the compatible pair of the inclusion and the identity of M: it *)
(* is r-linear from H^n(G,M) to H^n(subgroup_generated G h,M) and restricts  *)
(* representatives to the tuples of the subgroup. Restriction is transitive. *)
(* ------------------------------------------------------------------------- *)

let group_cohomology_restriction = new_definition
 `group_cohomology_restriction (G:K group) h (M:B group#(A->B->B))
                               (act:K->B->B) n =
        group_compatible_cohomology_map (subgroup_generated G h) M act n
         (\x:K. x) (\x:B. x)`;;

let GROUP_COHOMOLOGY_RESTRICTION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h n.
        group_module r G M act
        ==> module_homomorphism r
             (group_cohomology G M act n,
              group_cohomology (subgroup_generated G h) M act n)
             (group_cohomology_restriction G h M act n) /\
            !c. c IN group_cocycles G M act n
                ==> group_cohomology_restriction G h M act n
                     (group_cohomology_class G M act n c) =
                    group_cohomology_class (subgroup_generated G h) M act n
                     (RESTRICTION (group_tuples (subgroup_generated G h) n)
                                  c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[group_cohomology_restriction] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`; `G:K group`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `\x:K. x`; `\x:B. x`; `n:num`]
         GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; GROUP_HOMOMORPHISM_INCLUSION;
               MODULE_HOMOMORPHISM_ID] THEN
  REWRITE_TAC[group_compatible_cochain_map; o_DEF; ETA_AX]);;

let GROUP_COCYCLES_RESTRICTION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h n c.
        group_module r G M act /\ c IN group_cocycles G M act n
        ==> RESTRICTION (group_tuples (subgroup_generated G h) n) c IN
            group_cocycles (subgroup_generated G h) M act n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`; `G:K group`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `\x:K. x`; `\x:B. x`; `n:num`; `c:(num->K)->B`]
         GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; GROUP_HOMOMORPHISM_INCLUSION;
               MODULE_HOMOMORPHISM_ID] THEN
  REWRITE_TAC[group_compatible_cochain_map; o_DEF; ETA_AX]);;

let GROUP_COHOMOLOGY_RESTRICTION_TRANS = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h k n x.
        group_module r G M act /\ h SUBSET k /\
        x IN group_carrier(FST(group_cohomology G M act n))
        ==> group_cohomology_restriction (subgroup_generated G k) h M act n
             (group_cohomology_restriction G k M act n x) =
            group_cohomology_restriction G h M act n x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_cohomology_restriction] THEN
  ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `subgroup_generated G (k:K->bool)`; `M:B group#(A->B->B)`;
    `act:K->B->B`;
    `subgroup_generated G (h:K->bool)`; `M:B group#(A->B->B)`;
    `act:K->B->B`;
    `\x:K. x`; `\x:B. x`; `\x:K. x`; `\x:B. x`; `n:num`;
    `x:((num->K)->B)->bool`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; GROUP_HOMOMORPHISM_INCLUSION;
                 MODULE_HOMOMORPHISM_ID] THEN
    MP_TAC(ISPECL [`subgroup_generated G (k:K->bool)`; `h:K->bool`]
      GROUP_HOMOMORPHISM_INCLUSION) THEN
    ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT];
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[o_DEF]]);;

(* ------------------------------------------------------------------------- *)
(* Inflation. For N normal in G, the submodule M^N of the N-invariants is a  *)
(* module for quotient_group G N, and group_cohomology_inflation G N M act n *)
(* is the map of the compatible pair of the quotient map right_coset G N and *)
(* the inclusion of M^N in M: it is r-linear from H^n(G/N,M^N) to H^n(G,M)   *)
(* and sends the class of c to the class of t |-> c(right_coset G N o t).    *)
(* For normal subgroups V inside U, group_inflation_transition G U V M act n *)
(* is the inflation from G/U to G/V, the map of the compatible pair of the   *)
(* projection of G/V onto G/U and the inclusion of M^U in M^V. The           *)
(* transition maps compose, and they commute with restriction to a subgroup  *)
(* that contains the two normal subgroups. On cochains, inflation from G/U   *)
(* is the transition followed by inflation from G/V, and inflation is        *)
(* injective.                                                                *)
(* ------------------------------------------------------------------------- *)

let group_cohomology_inflation = new_definition
 `group_cohomology_inflation (G:K group) (N:K->bool) (M:B group#(A->B->B))
                             (act:K->B->B) n =
        group_compatible_cohomology_map G M act n (right_coset G N)
         (\x:B. x)`;;

let GROUP_COHOMOLOGY_INFLATION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N n.
        group_module r G M act /\ N normal_subgroup_of G
        ==> module_homomorphism r
             (group_cohomology (quotient_group G N)
               (module_on M (group_invariants (subgroup_generated G N) M act))
               (group_quotient_action act) n,
              group_cohomology G M act n)
             (group_cohomology_inflation G N M act n) /\
            !c. c IN group_cocycles (quotient_group G N)
                       (module_on M
                         (group_invariants (subgroup_generated G N) M act))
                       (group_quotient_action act) n
                ==> group_cohomology_inflation G N M act n
                     (group_cohomology_class (quotient_group G N)
                       (module_on M
                         (group_invariants (subgroup_generated G N) M act))
                       (group_quotient_action act) n c) =
                    group_cohomology_class G M act n
                     (RESTRICTION (group_tuples G n)
                        (\t. c(right_coset G N o t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[group_cohomology_inflation] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `quotient_group (G:K group) N`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated (G:K group) N) M (act:K->B->B)),
      SND M)`;
    `group_quotient_action (act:K->B->B)`;
    `M:B group#(A->B->B)`; `act:K->B->B`;
    `right_coset (G:K group) N`; `\x:B. x`; `n:num`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:K->bool`] GROUP_MODULE_QUOTIENT_GROUP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `group_invariants (subgroup_generated (G:K group) N)
                      (M:B group#(A->B->B)) (act:K->B->B)`]
   SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[PAIR; module_on] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_INVARIANTS THEN
    MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET; FST; SND;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC
        (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_ID];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_QUOTIENT_ACTION THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `M:B group#(A->B->B)`] THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[group_compatible_cochain_map]]);;

let GROUP_COCYCLES_INFLATION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N n c.
        group_module r G M act /\ N normal_subgroup_of G /\
        c IN group_cocycles (quotient_group G N)
              (module_on M (group_invariants (subgroup_generated G N) M act))
              (group_quotient_action act) n
        ==> RESTRICTION (group_tuples G n) (\t. c(right_coset G N o t)) IN
            group_cocycles G M act n`,
  REWRITE_TAC[module_on] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `quotient_group (G:K group) N`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated (G:K group) N) M (act:K->B->B)),
      SND M)`;
    `group_quotient_action (act:K->B->B)`;
    `M:B group#(A->B->B)`; `act:K->B->B`;
    `right_coset (G:K group) N`; `\x:B. x`; `n:num`;
    `c:(num->(K->bool))->B`]
   GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:K->bool`] GROUP_MODULE_QUOTIENT_GROUP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `group_invariants (subgroup_generated (G:K group) N)
                      (M:B group#(A->B->B)) (act:K->B->B)`]
   SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[PAIR; module_on] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_INVARIANTS THEN
    MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET; FST; SND;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC
        (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_ID];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_QUOTIENT_ACTION THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `M:B group#(A->B->B)`] THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[group_compatible_cochain_map]]);;

let group_inflation_transition = new_definition
 `group_inflation_transition (G:K group) (U:K->bool) V
                             (M:B group#(A->B->B)) (act:K->B->B) n =
        group_compatible_cohomology_map (quotient_group G V)
         (module_on M (group_invariants (subgroup_generated G V) M act))
         (group_quotient_action act) n
         (\X. right_coset G U (@g. g IN X)) (\x:B. x)`;;

(* The pair of the transition is compatible: for normal subgroups V inside   *)
(* U, the projection X |-> right_coset G U (@g. g IN X) of G/V onto          *)
(* G/U is a homomorphism, the U-invariants are V-invariants, and the two     *)
(* quotient actions agree on them.                                           *)
let GROUP_QUOTIENT_TRANSITION_COMPATIBLE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) U V.
        group_module r G M act /\
        U normal_subgroup_of G /\ V normal_subgroup_of G /\ V SUBSET U
        ==> group_module r (quotient_group G U)
             (module_on M (group_invariants (subgroup_generated G U) M act))
             (group_quotient_action act) /\
            group_module r (quotient_group G V)
             (module_on M (group_invariants (subgroup_generated G V) M act))
             (group_quotient_action act) /\
            group_homomorphism (quotient_group G V,quotient_group G U)
                               (\X. right_coset G U (@g. g IN X)) /\
            module_homomorphism r
             (module_on M (group_invariants (subgroup_generated G U) M act),
              module_on M (group_invariants (subgroup_generated G V) M act))
             (\x:B. x) /\
            (!g x. g IN group_carrier(quotient_group G V) /\
                   x IN group_carrier
                         (subgroup_generated (FST M)
                           (group_invariants (subgroup_generated G U) M act))
                   ==> group_quotient_action act
                        (right_coset G U (@h. h IN g)) x =
                       group_quotient_action act g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `U:K->bool`; `V:K->bool`]
                QUOTIENT_GROUP_TRANSITION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `V:K->bool`; `U:K->bool`]
                GROUP_INVARIANTS_SUBGROUP_GENERATED_MONO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `group_invariants (subgroup_generated (G:K group) U)
                      (M:B group#(A->B->B)) (act:K->B->B)`]
   SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `group_invariants (subgroup_generated (G:K group) V)
                      (M:B group#(A->B->B)) (act:K->B->B)`]
   SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[PAIR] THEN
  ASM_SIMP_TAC[SUBMODULE_GROUP_INVARIANTS; GROUP_MODULE_SUBGROUP_GENERATED]
  THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_MODULE_QUOTIENT_GROUP] THEN
  REWRITE_TAC[module_on] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `(subgroup_generated (FST(M:B group#(A->B->B)))
         (group_invariants (subgroup_generated (G:K group) U) M
            (act:K->B->B)),
        SND M)`;
      `M:B group#(A->B->B)`;
      `group_invariants (subgroup_generated (G:K group) V)
         (M:B group#(A->B->B)) (act:K->B->B)`;
      `\x:B. x`]
        (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC
        (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_ID];
      ASM_SIMP_TAC[IMAGE_ID; CARRIER_SUBGROUP_GENERATED_SUBGROUP]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP; QUOTIENT_GROUP] THEN
  REWRITE_TAC[FORALL_IN_GSPEC; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  X_GEN_TAC `y:K` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(x:B) IN group_invariants (subgroup_generated (G:K group) V)
                          (M:B group#(A->B->B)) (act:K->B->B)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `y:K`; `x:B`]
                GROUP_QUOTIENT_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `V:K->bool`; `y:K`; `x:B`]
                GROUP_QUOTIENT_ACTION) THEN
  ASM_SIMP_TAC[]);;

let GROUP_INFLATION_TRANSITION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) U V n.
        group_module r G M act /\
        U normal_subgroup_of G /\ V normal_subgroup_of G /\ V SUBSET U
        ==> module_homomorphism r
             (group_cohomology (quotient_group G U)
               (module_on M (group_invariants (subgroup_generated G U) M act))
               (group_quotient_action act) n,
              group_cohomology (quotient_group G V)
               (module_on M (group_invariants (subgroup_generated G V) M act))
               (group_quotient_action act) n)
             (group_inflation_transition G U V M act n) /\
            !z. z IN group_cocycles (quotient_group G U)
                       (module_on M
                         (group_invariants (subgroup_generated G U) M act))
                       (group_quotient_action act) n
                ==> group_inflation_transition G U V M act n
                     (group_cohomology_class (quotient_group G U)
                       (module_on M
                         (group_invariants (subgroup_generated G U) M act))
                       (group_quotient_action act) n z) =
                    group_cohomology_class (quotient_group G V)
                     (module_on M
                       (group_invariants (subgroup_generated G V) M act))
                     (group_quotient_action act) n
                     (group_compatible_cochain_map (quotient_group G V) n
                        (\X. right_coset G U (@g. g IN X)) (\x:B. x) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[group_inflation_transition] THEN
  MATCH_MP_TAC GROUP_COMPATIBLE_COHOMOLOGY_MAP THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `V:K->bool`]
                GROUP_QUOTIENT_TRANSITION_COMPATIBLE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[MODULE_ON]);;

(* The transition maps compose: for normal subgroups W inside V inside U,    *)
(* the transition from G/U to G/V followed by that from G/V to G/W is the    *)
(* transition from G/U to G/W.                                               *)
let GROUP_INFLATION_TRANSITION_COMPOSE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) U V W n x.
        group_module r G M act /\
        U normal_subgroup_of G /\ V normal_subgroup_of G /\
        W normal_subgroup_of G /\ W SUBSET V /\ V SUBSET U /\
        x IN group_carrier(FST(group_cohomology (quotient_group G U)
               (module_on M (group_invariants (subgroup_generated G U) M act))
               (group_quotient_action act) n))
        ==> group_inflation_transition G V W M act n
              (group_inflation_transition G U V M act n x) =
            group_inflation_transition G U W M act n x`,
  PURE_REWRITE_TAC[module_on] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `V:K->bool`]
    GROUP_QUOTIENT_TRANSITION_COMPATIBLE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `V:K->bool`; `W:K->bool`]
    GROUP_QUOTIENT_TRANSITION_COMPATIBLE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `W:K->bool`]
    GROUP_QUOTIENT_TRANSITION_COMPATIBLE) THEN
  ASM_REWRITE_TAC[module_on] THEN
  SUBGOAL_THEN `(W:K->bool) SUBSET U` ASSUME_TAC THENL
   [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_inflation_transition; module_on] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group G (U:K->bool)`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G (U:K->bool)) M
          (act:K->B->B)),SND M)`; `group_quotient_action (act:K->B->B)`;
    `quotient_group G (V:K->bool)`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G (V:K->bool)) M
          (act:K->B->B)),SND M)`; `group_quotient_action (act:K->B->B)`;
    `quotient_group G (W:K->bool)`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G (W:K->bool)) M
          (act:K->B->B)),SND M)`; `group_quotient_action (act:K->B->B)`;
    `\X. right_coset G (U:K->bool) (@g:K. g IN X)`; `\x:B. x`;
    `\X. right_coset G (V:K->bool) (@g:K. g IN X)`; `\x:B. x`;
    `n:num`; `x:((num->K->bool)->B)->bool`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `quotient_group G (U:K->bool)`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G (U:K->bool)) M
          (act:K->B->B)),SND M)`; `group_quotient_action (act:K->B->B)`] THEN
  ASM_SIMP_TAC[o_THM] THEN
  MP_TAC(ISPECL [`G:K group`; `U:K->bool`; `V:K->bool`]
    QUOTIENT_GROUP_TRANSITION) THEN
  MP_TAC(ISPECL [`G:K group`; `V:K->bool`; `W:K->bool`]
    QUOTIENT_GROUP_TRANSITION) THEN
  MP_TAC(ISPECL [`G:K group`; `U:K->bool`; `W:K->bool`]
    QUOTIENT_GROUP_TRANSITION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `(g:K->bool) IN group_carrier(quotient_group G (W:K->bool))` THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:K` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

(* The transition maps commute with restriction: for a subgroup U of G that  *)
(* contains V, restriction from G/V to U/V followed by the transition from   *)
(* U/V to U/W is the transition from G/V to G/W followed by restriction from *)
(* G/W to U/W. The subgroup U/V of G/V is {right_coset G V x | x IN U}.      *)
let GROUP_INFLATION_TRANSITION_RESTRICTION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) U V W n z.
        group_module r G M act /\ U subgroup_of G /\
        V normal_subgroup_of G /\ W normal_subgroup_of G /\
        W SUBSET V /\ V SUBSET U /\
        z IN group_carrier(FST(group_cohomology (quotient_group G V)
               (module_on M (group_invariants (subgroup_generated G V) M act))
               (group_quotient_action act) n))
        ==> group_inflation_transition (subgroup_generated G U) V W M act n
              (group_cohomology_restriction (quotient_group G V)
                 {right_coset G V x | x IN U}
                 (module_on M
                   (group_invariants (subgroup_generated G V) M act))
                 (group_quotient_action act) n z) =
            group_cohomology_restriction (quotient_group G W)
              {right_coset G W x | x IN U}
              (module_on M (group_invariants (subgroup_generated G W) M act))
              (group_quotient_action act) n
              (group_inflation_transition G V W M act n z)`,
  PURE_REWRITE_TAC[module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[group_inflation_transition; group_cohomology_restriction;
              module_on] THEN
  SUBGOAL_THEN `(W:K->bool) SUBSET U` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(V:K->bool) normal_subgroup_of subgroup_generated G U /\
    (W:K->bool) normal_subgroup_of subgroup_generated G U`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `V:K->bool`; `W:K->bool`]
    (PURE_REWRITE_RULE[module_on] GROUP_QUOTIENT_TRANSITION_COMPATIBLE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (U:K->bool)`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `V:K->bool`;
                 `W:K->bool`]
    (PURE_REWRITE_RULE[module_on] GROUP_QUOTIENT_TRANSITION_COMPATIBLE)) THEN
  MP_TAC(ISPECL [`G:K group`; `U:K->bool`; `V:K->bool`]
    QUOTIENT_GROUP_SUBGROUP_GENERATED) THEN
  MP_TAC(ISPECL [`G:K group`; `U:K->bool`; `W:K->bool`]
    QUOTIENT_GROUP_SUBGROUP_GENERATED) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
               SUBGROUP_GENERATED_IDEMPOT] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group G (V:K->bool)`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G (V:K->bool)) M
          (act:K->B->B)),SND M)`; `group_quotient_action (act:K->B->B)`;
    `subgroup_generated (quotient_group G (V:K->bool))
       {right_coset G V x | x IN U}`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G (V:K->bool)) M
          (act:K->B->B)),SND M)`; `group_quotient_action (act:K->B->B)`;
    `subgroup_generated (quotient_group G (W:K->bool))
       {right_coset G W x | x IN U}`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G (W:K->bool)) M
          (act:K->B->B)),SND M)`; `group_quotient_action (act:K->B->B)`;
    `\X:K->bool. X`; `\x:B. x`;
    `\X. right_coset (subgroup_generated G U) (V:K->bool) (@g:K. g IN X)`;
    `\x:B. x`; `n:num`; `z:((num->K->bool)->B)->bool`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; GROUP_HOMOMORPHISM_INCLUSION;
               MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group G (V:K->bool)`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G (V:K->bool)) M
          (act:K->B->B)),SND M)`; `group_quotient_action (act:K->B->B)`;
    `quotient_group G (W:K->bool)`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G (W:K->bool)) M
          (act:K->B->B)),SND M)`; `group_quotient_action (act:K->B->B)`;
    `subgroup_generated (quotient_group G (W:K->bool))
       {right_coset G W x | x IN U}`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G (W:K->bool)) M
          (act:K->B->B)),SND M)`; `group_quotient_action (act:K->B->B)`;
    `\X. right_coset G (V:K->bool) (@g:K. g IN X)`; `\x:B. x`;
    `\X:K->bool. X`; `\x:B. x`; `n:num`; `z:((num->K->bool)->B)->bool`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; GROUP_HOMOMORPHISM_INCLUSION;
               MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[o_DEF; RIGHT_COSET_SUBGROUP_GENERATED]);;

let GROUP_COMPATIBLE_COCHAIN_MAP_TRANSITION = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) U V n z.
        U normal_subgroup_of G /\ V normal_subgroup_of G /\ V SUBSET U /\
        z IN group_carrier(FST(group_cochains (quotient_group G U)
                (module_on M
                  (group_invariants (subgroup_generated G U) M act)) n))
        ==> group_compatible_cochain_map G n (right_coset G V) (\x:B. x)
             (group_compatible_cochain_map (quotient_group G V) n
               (\X. right_coset G U (@g. g IN X)) (\x:B. x) z) =
            group_compatible_cochain_map G n (right_coset G U) (\x:B. x) z`,
  PURE_REWRITE_TAC[module_on] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `U:K->bool`; `V:K->bool`]
                QUOTIENT_GROUP_TRANSITION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`quotient_group (G:K group) U`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated (G:K group) U) M (act:K->B->B)),
      SND M)`; `n:num`; `z:(num->K->bool)->B`] IN_GROUP_COCHAINS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[group_compatible_cochain_map; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `right_coset (G:K group) V o (t:num->K) IN
    group_tuples (quotient_group G V) n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_TUPLES_COMPOSE THEN EXISTS_TAC `G:K group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `(t:num->K) IN group_tuples G n` THEN
  ASM_SIMP_TAC[IN_GROUP_TUPLES]);;

let GROUP_COMPATIBLE_COCHAIN_MAP_QUOTIENT_INJECTIVE = prove
 (`!(G:K group) (N:B group#(A->B->B)) U n a a'.
        U normal_subgroup_of G /\
        a IN group_carrier(FST(group_cochains (quotient_group G U) N n)) /\
        a' IN group_carrier(FST(group_cochains (quotient_group G U) N n)) /\
        group_compatible_cochain_map G n (right_coset G U) (\x:B. x) a =
        group_compatible_cochain_map G n (right_coset G U) (\x:B. x) a'
        ==> a = a'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  REWRITE_TAC[IN_EXTENSIONAL] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `w:num->K->bool` THEN
  ASM_CASES_TAC `(w:num->K->bool) IN group_tuples (quotient_group G U) n`
  THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `(\i:num. @g:K. g IN w i) IN group_tuples G n /\
    !i. i < n ==> right_coset G U (@g:K. g IN w i) = w i`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(w:num->K->bool) IN group_tuples (quotient_group G U) n` THEN
    REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `U:K->bool`]
      QUOTIENT_GROUP_REPRESENTATIVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `\i:num. @g:K. g IN w i` o
    check (is_eq o concl)) THEN
  ASM_REWRITE_TAC[group_compatible_cochain_map; RESTRICTION] THEN
  SUBGOAL_THEN
   `right_coset (G:K group) U o (\i:num. @g:K. g IN w i) IN
    group_tuples (quotient_group G U) n /\
    !i. i < n ==> (right_coset (G:K group) U o (\i:num. @g:K. g IN w i)) i =
                  w i`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC GROUP_TUPLES_COMPOSE THEN EXISTS_TAC `G:K group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(a:(num->K->bool)->B) w = a s /\ (a':(num->K->bool)->B) w = a' s
    ==> a s = a' s ==> a w = a' w`) THEN
  CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Inflation along an epimorphism. Let p be an epimorphism from G' onto G    *)
(* with kernel h, and f a monomorphism from a G-module M onto the            *)
(* h-invariants of a G'-module N that is compatible with the actions through *)
(* p. Then X |-> p(@g. g IN X) is an isomorphism from G'/h onto G, and with  *)
(* f it induces an isomorphism from H^n(G,M) onto H^n(G'/h,N^h); the map of  *)
(* the compatible pair (p,f) from H^n(G,M) to H^n(G',N) is that isomorphism  *)
(* followed by inflation.                                                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_COMPATIBLE_COHOMOLOGY_MAP_EPIMORPHISM = prove
 (`!r G' G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':L->C->C) (p:L->K) f h n.
        group_module r G M act /\ group_module r G' N act' /\
        group_epimorphism (G',G) p /\ group_kernel (G',G) p = h /\
        module_monomorphism r (M,N) f /\
        group_image (FST M,FST N) f =
        group_invariants (subgroup_generated G' h) N act' /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> f(act (p g) x) = act' g (f x))
        ==> module_isomorphism r
             (group_cohomology G M act n,
              group_cohomology (quotient_group G' h)
               (module_on N
                 (group_invariants (subgroup_generated G' h) N act'))
               (group_quotient_action act') n)
             (group_compatible_cohomology_map (quotient_group G' h)
               (module_on N
                 (group_invariants (subgroup_generated G' h) N act'))
               (group_quotient_action act') n (\X. p(@g. g IN X)) f) /\
            !x. x IN group_carrier(FST(group_cohomology G M act n))
                ==> group_compatible_cohomology_map G' N act' n p f x =
                    group_cohomology_inflation G' h N act' n
                     (group_compatible_cohomology_map (quotient_group G' h)
                       (module_on N
                         (group_invariants (subgroup_generated G' h) N act'))
                       (group_quotient_action act') n
                       (\X. p(@g. g IN X)) f x)`,
  PURE_REWRITE_TAC[module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_epimorphism])
  THEN
  SUBGOAL_THEN `(h:L->bool) normal_subgroup_of G'` ASSUME_TAC THENL
   [ASM_MESON_TAC[NORMAL_SUBGROUP_GROUP_KERNEL]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `module r (M:B group#(A->B->B))` ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_MODULE_IMP_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G':L group`; `h:L->bool`] QUOTIENT_GROUP_REPRESENTATIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rep") THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G'
        ==> right_coset G' (h:L->bool) g IN
            group_carrier(quotient_group G' h)`
  (LABEL_TAC "coset") THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G':L group`; `G:K group`; `p:L->K`]
    FIRST_GROUP_EPIMORPHISM_THEOREM_EXPLICIT) THEN
  ASM_REWRITE_TAC[group_isomorphism; LEFT_AND_EXISTS_THM;
                  LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`pb:(L->bool)->K`; `pq:K->L->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pb")) THEN
  SUBGOAL_THEN
   `group_isomorphisms (quotient_group G' h,G)
      ((\X. (p:L->K)(@g. g IN X)),(pq:K->L->bool)) /\
    !g. g IN group_carrier G' ==> p(@x. x IN right_coset G' h g) = p g`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_ISOMORPHISMS_EQ THEN
      MAP_EVERY EXISTS_TAC [`pb:(L->bool)->K`; `pq:K->L->bool`] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    REMOVE_THEN "pb" (K ALL_TAC) THEN
    REWRITE_TAC[group_isomorphisms] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G':L group`; `N:C group#(A->C->C)`;
                 `act':L->C->C`; `h:L->bool`]
    (PURE_REWRITE_RULE[module_on] GROUP_MODULE_QUOTIENT_GROUP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G':L group`; `N:C group#(A->C->C)`;
                 `act':L->C->C`; `h:L->bool`]
    GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `f:B->C`]
    (PURE_REWRITE_RULE[module_on] MODULE_ISOMORPHISM_ONTO_IMAGE)) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [module_isomorphism] THEN
  REWRITE_TAC[module_isomorphisms; LEFT_IMP_EXISTS_THM; FST] THEN
  X_GEN_TAC `f':C->B` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!X x. X IN group_carrier(quotient_group G' h) /\
          x IN group_carrier(FST(M:B group#(A->B->B)))
          ==> (f:B->C)(act ((p:L->K)(@g. g IN X)) x) =
              group_quotient_action (act':L->C->C) X (f x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[group_quotient_action] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `quotient_group (G':L group) h`;
    `M:B group#(A->B->B)`; `act:K->B->B`;
    `(subgroup_generated (FST(N:C group#(A->C->C)))
       (group_invariants (subgroup_generated G' h) N (act':L->C->C)),
      SND N)`;
    `group_quotient_action (act':L->C->C)`;
    `\X. (p:L->K)(@g. g IN X)`; `pq:K->L->bool`; `f:B->C`; `f':C->B`;
    `n:num`]
   MODULE_ISOMORPHISMS_GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[FST; MODULE_ISOMORPHISMS_ISOMORPHISM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[group_cohomology_inflation] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `quotient_group (G':L group) h`;
    `(subgroup_generated (FST(N:C group#(A->C->C)))
       (group_invariants (subgroup_generated G' h) N (act':L->C->C)),
      SND N)`;
    `group_quotient_action (act':L->C->C)`;
    `G':L group`; `N:C group#(A->C->C)`; `act':L->C->C`;
    `\X. (p:L->K)(@g. g IN X)`; `f:B->C`; `right_coset (G':L group) h`;
    `\y:C. y`; `n:num`; `x:((num->K)->B)->bool`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET; FST] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(PURE_REWRITE_RULE[module_on]
        MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_ID];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_QUOTIENT_ACTION THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `N:C group#(A->C->C)`] THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`] THEN
  ASM_SIMP_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* The inflation-restriction sequence in degree 1. For N normal in G         *)
(* the sequence                                                              *)
(*                                                                           *)
(*   0 -> H^1(G/N,M^N) -> H^1(G,M) -> H^1(N,M)                               *)
(*                                                                           *)
(* is exact: inflation is a monomorphism and its image is the kernel of      *)
(* restriction. On cocycles: restriction kills inflated cocycles; an         *)
(* inflated cocycle that is a coboundary comes from a coboundary; and a      *)
(* cocycle that is a coboundary on N is, after subtracting a coboundary,     *)
(* zero on N, hence constant on the cosets of N with N-invariant values, so  *)
(* that it is inflated from G/N. The sequence is exact as well along an      *)
(* epimorphism onto G in the place of the quotient map.                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_INFLATION_RESTRICTION_1 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N c.
        group_module r G M act /\ N normal_subgroup_of G /\
        c IN group_cocycles (quotient_group G N)
               (module_on M (group_invariants (subgroup_generated G N) M act))
               (group_quotient_action act) 1
        ==> RESTRICTION (group_tuples (subgroup_generated G N) 1)
             (RESTRICTION (group_tuples G 1) (\t. c(right_coset G N o t))) =
            group_id(FST(group_cochains (subgroup_generated G N) M 1))`,
  PURE_REWRITE_TAC[module_on] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `!x:K. x IN N ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:K->bool`] GROUP_MODULE_QUOTIENT_GROUP) THEN
  ASM_REWRITE_TAC[module_on] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group (G:K group) N`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated (G:K group) N) M (act:K->B->B)),
      SND M)`;
    `group_quotient_action (act:K->B->B)`; `c:(num->(K->bool))->B`]
   GROUP_COCYCLES_1_ID) THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_ID; FST; CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_TAC THEN
  UNDISCH_TAC
   `c IN group_cocycles (quotient_group (G:K group) N)
          (subgroup_generated (FST(M:B group#(A->B->B)))
            (group_invariants (subgroup_generated G N) M (act:K->B->B)),
           SND M)
          (group_quotient_action act) 1` THEN
  REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN
  MP_TAC(ISPECL
   [`quotient_group (G:K group) N`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated (G:K group) N) M (act:K->B->B)),
      SND M)`; `1`] IN_GROUP_COCHAINS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  STRIP_TAC THEN
  REWRITE_TAC[GROUP_COCHAINS] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(t:num->K) IN group_tuples G 1 /\ t 0 IN N`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(t:num->K) IN group_tuples (subgroup_generated G N) 1` THEN
    ASM_SIMP_TAC[IN_GROUP_TUPLES; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 ARITH_RULE `0 < 1`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN
   `(c:(num->(K->bool))->B)(right_coset G N o t) = c(\i. N)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    can (term_match [] `!s t. (!i. i < 1 ==> s i = t i)
                              ==> (c:(num->(K->bool))->B) s = c t`)
        (concl th))) THEN
  REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`; o_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]);;

let GROUP_INFLATION_1_INJECTIVE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N c.
        group_module r G M act /\ N normal_subgroup_of G /\
        c IN group_cocycles (quotient_group G N)
               (module_on M (group_invariants (subgroup_generated G N) M act))
               (group_quotient_action act) 1 /\
        RESTRICTION (group_tuples G 1) (\t. c(right_coset G N o t)) IN
        group_coboundaries G M act 1
        ==> c IN group_coboundaries (quotient_group G N)
                   (module_on M
                     (group_invariants (subgroup_generated G N) M act))
                   (group_quotient_action act) 1`,
  PURE_REWRITE_TAC[module_on] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `!x:K. x IN N ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:K->bool`] GROUP_MODULE_QUOTIENT_GROUP) THEN
  ASM_REWRITE_TAC[module_on] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `group_invariants (subgroup_generated (G:K group) N)
                      (M:B group#(A->B->B)) (act:K->B->B)`]
   SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_INVARIANTS THEN
    MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group (G:K group) N`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated (G:K group) N) M (act:K->B->B)),
      SND M)`;
    `group_quotient_action (act:K->B->B)`; `c:(num->(K->bool))->B`]
   GROUP_COCYCLES_1_ID) THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_ID; FST; CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_TAC THEN
  UNDISCH_TAC
   `RESTRICTION (group_tuples G 1) (\t. c(right_coset (G:K group) N o t)) IN
    group_coboundaries G (M:B group#(A->B->B)) (act:K->B->B) 1` THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP GROUP_COBOUNDARIES_1 th]) o
    check (fun th -> rand(concl th) = `act:K->B->B`)) THEN
  REWRITE_TAC[principal_crossed_homomorphisms; group_div; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (c:(num->(K->bool))->B)(\i. right_coset G N g) =
            group_mul (FST(M:B group#(A->B->B))) ((act:K->B->B) g m)
                      (group_inv (FST M) m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `g:K` o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RESTRICTION; IN_GROUP_TUPLES; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `m IN group_invariants (subgroup_generated (G:K group) N)
                          (M:B group#(A->B->B)) (act:K->B->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[group_invariants; IN_ELIM_THM;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `right_coset (G:K group) N y = N` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:K` o check (is_forall o concl)) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[REWRITE_RULE[group_div] GROUP_DIV_EQ_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group (G:K group) N`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated (G:K group) N) M (act:K->B->B)),
      SND M)`;
    `group_quotient_action (act:K->B->B)`; `c:(num->(K->bool))->B`]
   GROUP_COBOUNDARIES_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `c IN group_cocycles (quotient_group (G:K group) N)
            (subgroup_generated (FST(M:B group#(A->B->B)))
              (group_invariants (subgroup_generated G N) M (act:K->B->B)),
             SND M)
            (group_quotient_action act) 1` THEN
    SIMP_TAC[group_cocycles; group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[principal_crossed_homomorphisms; group_div; IN_IMAGE; FST;
              SND] THEN
  EXISTS_TAC `m:B` THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(MESON[]
   `!(H:B group) a b y. a = b ==> group_mul H b y = group_mul H a y`) THEN
  MATCH_MP_TAC GROUP_QUOTIENT_ACTION THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `M:B group#(A->B->B)`] THEN
  ASM_REWRITE_TAC[]);;

let GROUP_COCYCLES_1_NORMAL_CONSTANT = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N f.
        group_module r G M act /\ N normal_subgroup_of G /\
        f IN group_cocycles G M act 1 /\
        (!n. n IN N ==> f(\i:num. n) = group_id(FST M))
        ==> (!g. g IN group_carrier G
                 ==> f(\i:num. g) IN
                     group_invariants (subgroup_generated G N) M act) /\
            (!g y. g IN group_carrier G /\ y IN right_coset G N g
                   ==> f(\i:num. y) = f(\i. g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `!x:K. x IN N ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  UNDISCH_TAC
   `f IN group_cocycles (G:K group) (M:B group#(A->B->B)) (act:K->B->B) 1` THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP GROUP_COCYCLES_1 th]) o
    check (fun th -> rand(concl th) = `act:K->B->B`)) THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
  SIMP_TAC[RESTRICTION; GROUP_MUL] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g:K n. g IN group_carrier G /\ n IN N
            ==> (act:K->B->B) n ((f:(num->K)->B)(\i:num. g)) = f(\i. g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ABBREV_TAC `c = group_mul G (group_inv G g) (group_mul G n (g:K))` THEN
    SUBGOAL_THEN `(c:K) IN N` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN
      ASM_SIMP_TAC[IN_NORMAL_SUBGROUP_CONJUGATE_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G n g = group_mul G g (c:K)` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_RINV;
                   GROUP_MUL_LID];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`g:K`; `c:K`] th) THEN
      MP_TAC(SPECL [`n:K`; `g:K`] th)) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[group_invariants; IN_ELIM_THM;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:K` (X_CHOOSE_THEN `w:K` STRIP_ASSUME_TAC))) THEN
  ASM_SIMP_TAC[GROUP_MUL_LID]);;

let GROUP_RESTRICTION_1_KERNEL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N f.
        group_module r G M act /\ N normal_subgroup_of G /\
        f IN group_cocycles G M act 1 /\
        RESTRICTION (group_tuples (subgroup_generated G N) 1) f IN
        group_coboundaries (subgroup_generated G N) M act 1
        ==> ?c. c IN group_cocycles (quotient_group G N)
                       (module_on M
                         (group_invariants (subgroup_generated G N) M act))
                       (group_quotient_action act) 1 /\
                group_div (FST(group_cochains G M 1)) f
                 (RESTRICTION (group_tuples G 1)
                   (\t. c(right_coset G N o t))) IN
                group_coboundaries G M act 1`,
  PURE_REWRITE_TAC[module_on; group_div] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `!x:K. x IN N ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:K->bool`] GROUP_MODULE_QUOTIENT_GROUP) THEN
  ASM_REWRITE_TAC[module_on] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `group_invariants (subgroup_generated (G:K group) N)
                      (M:B group#(A->B->B)) (act:K->B->B)`]
   SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_INVARIANTS THEN
    MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  UNDISCH_TAC
   `RESTRICTION (group_tuples (subgroup_generated (G:K group) N) 1) f IN
    group_coboundaries (subgroup_generated G N) (M:B group#(A->B->B))
                       (act:K->B->B) 1` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated (G:K group) N`; `M:B group#(A->B->B)`;
    `act:K->B->B`;
    `RESTRICTION (group_tuples (subgroup_generated (G:K group) N) 1)
                 (f:(num->K)->B)`]
   GROUP_COBOUNDARIES_1) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[principal_crossed_homomorphisms; group_div; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!n. n IN N
        ==> (f:(num->K)->B)(\i:num. n) =
            group_mul (FST(M:B group#(A->B->B))) ((act:K->B->B) n m)
                      (group_inv (FST M) m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `n:K` o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RESTRICTION; IN_GROUP_TUPLES;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  ABBREV_TAC `dm = group_coboundary (G:K group) (M:B group#(A->B->B))
                                   (act:K->B->B) 0 (\t:num->K. m)` THEN
  SUBGOAL_THEN
   `dm IN group_coboundaries (G:K group) (M:B group#(A->B->B))
                             (act:K->B->B) 1 /\
    dm IN group_cocycles G M act 1 /\
    dm IN group_carrier(FST(group_cochains G M 1)) /\
    !t. t IN group_tuples G 1
        ==> dm t = group_mul (FST M) (act (t 0) m) (group_inv (FST M) m)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ (q ==> r) /\ s
                       ==> p /\ q /\ r /\ s`) THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "dm" THEN REWRITE_TAC[GROUP_COBOUNDARIES_1_ALT] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN
      REWRITE_TAC[GROUP_COCHAINS_0] THEN
      EXISTS_TAC `m:B` THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[GROUP_COBOUNDARIES_SUBSET_COCYCLES; SUBSET];
      SIMP_TAC[group_cocycles; group_kernel; IN_ELIM_THM];
      MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`; `m:B`]
                    GROUP_COBOUNDARY_0_CONST) THEN
      ASM_REWRITE_TAC[group_div] THEN DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  ABBREV_TAC
   `f' = group_mul (FST(group_cochains (G:K group) (M:B group#(A->B->B)) 1))
          (group_inv (FST(group_cochains G M 1)) dm) (f:(num->K)->B)` THEN
  SUBGOAL_THEN
   `f' IN group_cocycles (G:K group) (M:B group#(A->B->B)) (act:K->B->B) 1 /\
    !g. g IN group_carrier G
        ==> f'(\i:num. g) =
            group_mul (FST M)
             (group_inv (FST M) (group_mul (FST M) (act g m)
                                           (group_inv (FST M) m)))
             ((f:(num->K)->B)(\i. g))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "f'" THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                     `act:K->B->B`; `1`] SUBGROUP_GROUP_COCYCLES) THEN
      ASM_SIMP_TAC[subgroup_of];
      REPEAT STRIP_TAC THEN EXPAND_TAC "f'" THEN
      REWRITE_TAC[GROUP_COCHAINS] THEN
      ASM_SIMP_TAC[RESTRICTION; IN_GROUP_TUPLES]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n IN N ==> (f':(num->K)->B)(\i:num. n) =
    group_id(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC GROUP_MUL_LINV THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `N:K->bool`; `f':(num->K)->B`]
         GROUP_COCYCLES_1_NORMAL_CONSTANT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `f' IN group_carrier(FST(group_cochains (G:K group)
                              (M:B group#(A->B->B)) 1)) /\
    !g h. g IN group_carrier G /\ h IN group_carrier G
          ==> (f':(num->K)->B)(\i:num. group_mul G g h) =
              group_mul (FST M) (f'(\i. g)) ((act:K->B->B) g (f'(\i. h)))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `f' IN group_cocycles (G:K group) (M:B group#(A->B->B))
                                      (act:K->B->B) 1` THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP GROUP_COCYCLES_1 th]) o
      check (fun th -> rand(concl th) = `act:K->B->B`)) THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
    SIMP_TAC[RESTRICTION; GROUP_MUL];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = RESTRICTION (group_tuples (quotient_group (G:K group) N) 1)
          (\t. (f':(num->K)->B)(\i:num. @g:K. g IN t 0))` THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (c:(num->(K->bool))->B)(\i:num. right_coset (G:K group) N g) =
            (f':(num->K)->B)(\i. g)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN EXPAND_TAC "c" THEN
    SUBGOAL_THEN
     `(\i:num. right_coset (G:K group) N g) IN
      group_tuples (quotient_group G N) 1`
     (fun th -> REWRITE_TAC[th; RESTRICTION]) THENL
     [REWRITE_TAC[IN_GROUP_TUPLES] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match []
      `!g y. g IN group_carrier (G:K group) /\ y IN right_coset G N g
             ==> (f':(num->K)->B)(\i:num. y) = f'(\i. g)`) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `g:K` THEN
    MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_tuples (quotient_group (G:K group) N) 1
        ==> ?g. g IN group_carrier G /\ t 0 = right_coset G N g`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GROUP_TUPLES] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM; ARITH_RULE `0 < 1`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:(num->(K->bool))->B) IN
    group_carrier(FST(group_cochains (quotient_group (G:K group) N)
     (subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G N) M (act:K->B->B)),
      SND M) 1))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`quotient_group (G:K group) N`;
      `(subgroup_generated (FST(M:B group#(A->B->B)))
         (group_invariants (subgroup_generated (G:K group) N) M
                           (act:K->B->B)),
        SND M)`; `1`] IN_GROUP_COCHAINS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    EXPAND_TAC "c" THEN
    MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN BETA_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `t:num->(K->bool)` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:num->(K->bool)` o check (fun th ->
        can (term_match []
             `!t. t IN group_tuples (quotient_group (G:K group) N) 1
                 ==> ?g. g IN group_carrier G /\ t 0 = right_coset G N g`)
            (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:K` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(f':(num->K)->B)(\i:num. @y. y IN right_coset G N g) = f'(\i. g)`
       SUBST1_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match []
          `!g y. g IN group_carrier (G:K group) /\ y IN right_coset G N g
                 ==> (f':(num->K)->B)(\i:num. y) = f'(\i. g)`)
          (concl th))) THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `g:K` THEN
        MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`FST(M:B group#(A->B->B))`;
          `group_invariants (subgroup_generated (G:K group) N)
                            (M:B group#(A->B->B)) (act:K->B->B)`]
         CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match []
          `!g. g IN group_carrier (G:K group)
               ==> (f':(num->K)->B)(\i:num. g) IN
                   group_invariants (subgroup_generated G N)
                                    (M:B group#(A->B->B)) (act:K->B->B)`)
              (concl th))) THEN
        ASM_REWRITE_TAC[]];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (is_forall o concl)) THEN
      SIMP_TAC[ARITH_RULE `0 < 1`]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> can (find_term ((=)
    `group_inv (FST(M:B group#(A->B->B)))
      (group_mul (FST M) ((act:K->B->B) g m) (group_inv (FST M) m))`))
    (concl th))) THEN
  MP_TAC(ISPECL
     [`quotient_group (G:K group) N`;
      `(subgroup_generated (FST(M:B group#(A->B->B)))
         (group_invariants (subgroup_generated (G:K group) N) M
                           (act:K->B->B)),
        SND M)`; `1`; `c:(num->(K->bool))->B`] IN_GROUP_COCHAINS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `1`;
                 `f':(num->K)->B`] IN_GROUP_COCHAINS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g y. g IN group_carrier G /\
          y IN group_invariants (subgroup_generated G N)
                                (M:B group#(A->B->B)) (act:K->B->B)
          ==> group_quotient_action act (right_coset (G:K group) N g) y =
              act g y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_QUOTIENT_ACTION THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `M:B group#(A->B->B)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:(num->(K->bool))->B) IN
    group_cocycles (quotient_group (G:K group) N)
     (subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G N) M (act:K->B->B)),
      SND M)
     (group_quotient_action act) 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `quotient_group (G:K group) N`;
      `(subgroup_generated (FST(M:B group#(A->B->B)))
         (group_invariants (subgroup_generated (G:K group) N) M
                           (act:K->B->B)),
        SND M)`; `group_quotient_action (act:K->B->B)`;
      `c:(num->(K->bool))->B`] GROUP_COCYCLES_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                RESTRICTION_IN_EXTENSIONAL] THEN
    SIMP_TAC[RESTRICTION; GROUP_MUL] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_GROUP_TUPLES];
      ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC; IMP_CONJ;
                 RIGHT_FORALL_IMP_THM; GROUP_SETMUL_RIGHT_COSET; GROUP_MUL;
                 FST; CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (group_tuples G 1)
     (\t. (c:(num->(K->bool))->B)(right_coset (G:K group) N o t)) = f'`
  ASSUME_TAC THENL
   [REWRITE_TAC[RESTRICTION_UNIQUE] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[IN]; ALL_TAC] THEN
    X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:num->K) 0 IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(t:num->K) IN group_tuples G 1` THEN
      SIMP_TAC[IN_GROUP_TUPLES; ARITH_RULE `0 < 1`];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(c:(num->(K->bool))->B)(\i. right_coset (G:K group) N (t 0))` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match []
        `!s t. (!i. i < 1 ==> s i = t i)
               ==> (c:(num->(K->bool))->B) s = c t`) (concl th))) THEN
      REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`; o_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match []
      `!s t. (!i. i < 1 ==> s i = t i) ==> (f':(num->K)->B) s = f' t`)
      (concl th))) THEN
    REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `c:(num->(K->bool))->B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(f:(num->K)->B) IN group_carrier(FST(group_cochains (G:K group)
                         (M:B group#(A->B->B)) 1))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `f IN group_cocycles (G:K group) (M:B group#(A->B->B))
                                     (act:K->B->B) 1` THEN
    SIMP_TAC[group_cocycles; group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `f':(num->K)->B`)) THEN
  EXPAND_TAC "f'" THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `f':(num->K)->B`)) THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
               GROUP_MUL_LID; GROUP_INV; GROUP_MUL]);;

let GROUP_COHOMOLOGY_INFLATION_RESTRICTION_1 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N.
        group_module r G M act /\ N normal_subgroup_of G
        ==> module_monomorphism r
             (group_cohomology (quotient_group G N)
               (module_on M (group_invariants (subgroup_generated G N) M act))
               (group_quotient_action act) 1,
              group_cohomology G M act 1)
             (group_cohomology_inflation G N M act 1) /\
            module_exactness r
             (group_cohomology (quotient_group G N)
               (module_on M (group_invariants (subgroup_generated G N) M act))
               (group_quotient_action act) 1,
              group_cohomology G M act 1,
              group_cohomology (subgroup_generated G N) M act 1)
             (group_cohomology_inflation G N M act 1,
              group_cohomology_restriction G N M act 1)`,
  PURE_REWRITE_TAC[module_on] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:K->bool`] GROUP_MODULE_QUOTIENT_GROUP) THEN
  ASM_REWRITE_TAC[module_on] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_module r (subgroup_generated (G:K group) N) (M:B group#(A->B->B))
                 (act:K->B->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:K->bool`; `1`]
         GROUP_COHOMOLOGY_INFLATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:K->bool`; `1`]
         GROUP_COHOMOLOGY_RESTRICTION) THEN
  ASM_REWRITE_TAC[module_on] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `1`] GROUP_COHOMOLOGY_CLASS_CLAUSES) THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_group (G:K group) N`;
                 `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated (G:K group) N) M (act:K->B->B)),
      SND M)`; `group_quotient_action (act:K->B->B)`; `1`]
         GROUP_COHOMOLOGY_CLASS_CLAUSES) THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) N`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1`]
         GROUP_COHOMOLOGY_CLASS_CLAUSES) THEN
  ASM_REWRITE_TAC[group_div] THEN STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. c IN group_cocycles (quotient_group (G:K group) N)
    ((subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated (G:K group) N) M (act:K->B->B)),
      SND M)) (group_quotient_action (act:K->B->B)) 1
        ==> RESTRICTION (group_tuples G 1)
             (\t. (c:(num->(K->bool))->B)(right_coset G N o t)) IN
            group_cocycles G (M:B group#(A->B->B)) act 1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `quotient_group (G:K group) N`;
                   `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated (G:K group) N) M (act:K->B->B)),
      SND M)`; `group_quotient_action (act:K->B->B)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`;
                   `right_coset (G:K group) N`; `\x:B. x`; `1`;
                   `c:(num->(K->bool))->B`]
           GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES) THEN
    REWRITE_TAC[group_compatible_cochain_map] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
      `group_invariants (subgroup_generated (G:K group) N)
                        (M:B group#(A->B->B)) (act:K->B->B)`]
     SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [MATCH_MP_TAC SUBMODULE_GROUP_INVARIANTS THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    ASM_SIMP_TAC[FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC
        (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_ID];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_QUOTIENT_ACTION THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `M:B group#(A->B->B)`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_cocycles G (M:B group#(A->B->B)) (act:K->B->B) 1
        ==> RESTRICTION (group_tuples (subgroup_generated (G:K group) N) 1)
                        f IN
            group_cocycles (subgroup_generated G N) M act 1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) N`; `G:K group`;
                   `M:B group#(A->B->B)`; `act:K->B->B`;
                   `M:B group#(A->B->B)`; `act:K->B->B`;
                   `\x:K. x`; `\x:B. x`; `1`; `f:(num->K)->B`]
           GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES) THEN
    REWRITE_TAC[group_compatible_cochain_map; o_DEF; ETA_AX] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_INCLUSION; MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) N`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1`]
                SUBMODULE_GROUP_COBOUNDARIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
             ONCE_REWRITE_RULE[GSYM PAIR]) THEN
  REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) N`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1`]
                SUBGROUP_GROUP_COCYCLES) THEN
  ASM_REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN
    MP_TAC(ISPECL
     [`FST(group_cohomology (quotient_group (G:K group) N)
           ((subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated (G:K group) N) M (act:K->B->B)),
      SND M)) (group_quotient_action (act:K->B->B)) 1)`;
      `FST(group_cohomology (G:K group) (M:B group#(A->B->B))
                            (act:K->B->B) 1)`;
      `group_cohomology_inflation (G:K group) N (M:B group#(A->B->B))
                                  (act:K->B->B) 1`]
     GROUP_MONOMORPHISM_ALT) THEN
    REWRITE_TAC[group_monomorphism] THEN
    SUBGOAL_THEN
     `group_homomorphism
       (FST(group_cohomology (quotient_group (G:K group) N)
            ((subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated (G:K group) N) M (act:K->B->B)),
      SND M)) (group_quotient_action (act:K->B->B)) 1),
        FST(group_cohomology (G:K group) (M:B group#(A->B->B))
                             (act:K->B->B) 1))
       (group_cohomology_inflation G N M act 1)`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
      check (fun th -> rand(concl th) =
             `group_quotient_action (act:K->B->B)`)) THEN
    REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `c:(num->(K->bool))->B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[module_on] GROUP_INFLATION_1_INJECTIVE) THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[module_exactness] THEN
  REWRITE_TAC[group_image; group_kernel] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) =
           `group_quotient_action (act:K->B->B)`)) THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
    check (fun th -> rand(concl th) = `act:K->B->B` &&
                     rand(rator(rator(concl th))) = `G:K group`)) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:(num->(K->bool))->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `N:K->bool`; `c:(num->(K->bool))->B`]
           GROUP_INFLATION_RESTRICTION_1) THEN
    ASM_REWRITE_TAC[module_on] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    EXISTS_TAC `RESTRICTION (group_tuples G 1)
                 (\t. (c:(num->(K->bool))->B)(right_coset (G:K group)
                                              N o t))` THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV] THEN
    SUBGOAL_THEN
     `RESTRICTION (group_tuples G 1)
       (\t. (c:(num->(K->bool))->B)(right_coset (G:K group) N o t)) IN
      group_cocycles G (M:B group#(A->B->B)) (act:K->B->B) 1`
    MP_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `right_coset (G:K group) N`)) (concl th) &&
        can (find_term ((=) `group_cocycles (G:K group) (M:B group#(A->B->B))
                                            (act:K->B->B) 1`))
            (concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `1`] SUBMODULE_GROUP_COBOUNDARIES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
               ONCE_REWRITE_RULE[GSYM PAIR]) THEN
    SIMP_TAC[subgroup_of];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `x:((num->K)->B)->bool` THEN X_GEN_TAC `f:(num->K)->B` THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:K->bool`; `f:(num->K)->B`]
         GROUP_RESTRICTION_1_KERNEL) THEN
  ASM_REWRITE_TAC[module_on; group_div] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->(K->bool))->B` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC
   `group_cohomology_class (quotient_group (G:K group) N)
     (subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G N) M (act:K->B->B)),
      SND M)
     (group_quotient_action act) 1
     (c:(num->(K->bool))->B)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; EXISTS_TAC `c:(num->(K->bool))->B` THEN
                                   ASM_REWRITE_TAC[]]);;

(* The sequence in degree 1 along an epimorphism: for p, f and h as in       *)
(* GROUP_COMPATIBLE_COHOMOLOGY_MAP_EPIMORPHISM, the map of the pair (p,f)    *)
(* and the restriction to h form an exact sequence                           *)
(* 0 -> H^1(G,M) -> H^1(G',N) -> H^1(h,N).                                   *)
let GROUP_COHOMOLOGY_COMPATIBLE_INFLATION_RESTRICTION_1 = prove
 (`!r G' G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':L->C->C) (p:L->K) f h.
        group_module r G M act /\ group_module r G' N act' /\
        group_epimorphism (G',G) p /\ group_kernel (G',G) p = h /\
        module_monomorphism r (M,N) f /\
        group_image (FST M,FST N) f =
        group_invariants (subgroup_generated G' h) N act' /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> f(act (p g) x) = act' g (f x))
        ==> module_monomorphism r
             (group_cohomology G M act 1,group_cohomology G' N act' 1)
             (group_compatible_cohomology_map G' N act' 1 p f) /\
            module_exactness r
             (group_cohomology G M act 1,group_cohomology G' N act' 1,
              group_cohomology (subgroup_generated G' h) N act' 1)
             (group_compatible_cohomology_map G' N act' 1 p f,
              group_cohomology_restriction G' h N act' 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_epimorphism])
  THEN
  SUBGOAL_THEN `(h:L->bool) normal_subgroup_of G'` ASSUME_TAC THENL
   [ASM_MESON_TAC[NORMAL_SUBGROUP_GROUP_KERNEL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G':L group`; `G:K group`; `M:B group#(A->B->B)`;
    `act:K->B->B`; `N:C group#(A->C->C)`; `act':L->C->C`; `p:L->K`;
    `f:B->C`; `h:L->bool`; `1`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `i = group_compatible_cohomology_map (quotient_group G' h)
         (module_on (N:C group#(A->C->C))
           (group_invariants (subgroup_generated G' h) N (act':L->C->C)))
         (group_quotient_action act') 1 (\X. (p:L->K)(@g. g IN X))
         (f:B->C)` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM)
   (LABEL_TAC "fac")) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G':L group`; `N:C group#(A->C->C)`;
                 `act':L->C->C`; `h:L->bool`]
    GROUP_COHOMOLOGY_INFLATION_RESTRICTION_1) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE; module_exactness] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ex")))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G':L group`; `G:K group`; `M:B group#(A->B->B)`;
    `act:K->B->B`; `N:C group#(A->C->C)`; `act':L->C->C`; `p:L->K`;
    `f:B->C`; `1`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  FIRST_ASSUM(fun th ->
    ASM_REWRITE_TAC[MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM th]) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[FUN_IN_IMAGE];
    USE_THEN "ex" (SUBST1_TAC o SYM) THEN REWRITE_TAC[group_image] THEN
    MATCH_MP_TAC(SET_RULE
     `!h:A->B. (!x. x IN s ==> (f:A->C) x = g(h x)) /\ IMAGE h s = t
               ==> IMAGE f s = IMAGE g t`) THEN
    EXISTS_TAC
     `i:(((num->K)->B)->bool)->((num->L->bool)->C)->bool` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Corestriction in degree 1. Let h be a subgroup of G of finite index, and  *)
(* r(X) = @y. y IN X the representative of a left coset X of h. The          *)
(* corestriction of a 1-cochain f of h is the 1-cochain of G that sends g to *)
(* the sum over the cosets X of                                              *)
(*                                                                           *)
(*   r(g X) f(group_transfer_element G g X)                                  *)
(*                                                                           *)
(* (group_corestriction_cochain_1), where the transfer element               *)
(* r(g X)^-1 g r(X) lies in h. It maps cocycles to cocycles and              *)
(* coboundaries to coboundaries and is r-linear, so that it induces the      *)
(* r-linear map group_cohomology_corestriction_1 G h M act from H^1(h,M) to  *)
(* H^1(G,M). For a 1-cocycle f of G, the corestriction of its restriction to *)
(* h is [G:h] f plus a coboundary: cor o res = [G:h] in degree 1. In degree  *)
(* 0 the corestriction is the relative norm group_module_relative_norm of    *)
(* Algebra/group_modules.ml.                                                 *)
(* ------------------------------------------------------------------------- *)

let group_corestriction_cochain_1 = new_definition
 `group_corestriction_cochain_1 (G:K group) h (M:B group#(A->B->B))
                                (act:K->B->B) (f:(num->K)->B) =
        RESTRICTION (group_tuples G 1)
         (\t. group_sum (FST M) {left_coset G g h |g| g IN group_carrier G}
               (\X. act (@y. y IN left_coset G (t 0) X)
                        (f(\i:num. group_transfer_element G (t 0) X))))`;;

let GROUP_CORESTRICTION_COCHAIN_1 = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) h f.
        group_corestriction_cochain_1 G h M act f IN
        group_carrier(FST(group_cochains G M 1)) /\
        !g. g IN group_carrier G
            ==> group_corestriction_cochain_1 G h M act f (\i. g) =
                group_sum (FST M)
                  {left_coset G g h |g| g IN group_carrier G}
                 (\X. act (@y. y IN left_coset G g X)
                          (f(\i:num. group_transfer_element G g X)))`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_GROUP_COCHAINS] THEN
    REWRITE_TAC[group_corestriction_cochain_1] THEN
    MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN BETA_TAC THEN
    REWRITE_TAC[GROUP_SUM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[ARITH_RULE `0 < 1`] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[group_corestriction_cochain_1] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_GROUP_TUPLES]]);;

let GROUP_CORESTRICTION_COCYCLES_1 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h f.
        group_module r G M act /\ h subgroup_of G /\
        FINITE(group_cosets G h) /\
        f IN group_cocycles (subgroup_generated G h) M act 1
        ==> group_corestriction_cochain_1 G h M act f IN
            group_cocycles G M act 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {left_coset G g (h:K->bool) |g| g IN group_carrier G}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_LEFT_COSETS_GROUP_COSETS]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `f:(num->K)->B`]
         GROUP_COCYCLES_1_CROSSED) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `f:(num->K)->B`]
         GROUP_CORESTRICTION_COCHAIN_1) THEN
  STRIP_TAC THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP GROUP_COCYCLES_1 th]) o
    check (fun th -> concl th =
      `group_module r (G:K group) (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
  ASM_REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                  RESTRICTION_IN_EXTENSIONAL] THEN
  SIMP_TAC[RESTRICTION; GROUP_MUL] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_SUM] THEN
  MAP_EVERY X_GEN_TAC [`g:K`; `g':K`] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B)))
     {left_coset G g h |g| g IN group_carrier (G:K group)}
     (\X. group_mul (FST M)
           ((act:K->B->B) (@y. y IN left_coset G g (left_coset G g' X))
                (f(\i:num. group_transfer_element G g (left_coset G g' X))))
           (act (@y. y IN left_coset G g (left_coset G g' X))
                (act (group_transfer_element G g (left_coset G g' X))
                     ((f:(num->K)->B)(\i:num. group_transfer_element G g'
                                      X)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`; `g':K`; `X:K->bool`]
                  GROUP_TRANSFER_ELEMENT_MUL) THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g':K`; `X:K->bool`]
                  GROUP_TRANSFER_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`;
                   `left_coset G g' (X:K->bool)`] GROUP_TRANSFER_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!k. k IN h ==> (k:K) IN group_carrier G`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!(H:B group) k (f:(K->bool)->B) g a b.
      group_sum H k (\i. group_mul H (f i) (g i)) =
      group_mul H (group_sum H k f) (group_sum H k g) /\
      group_sum H k f = a /\ group_sum H k g = b
      ==> group_sum H k (\i. group_mul H (f i) (g i)) = group_mul H a b`) THEN
  SUBGOAL_THEN
   `!X. X IN {left_coset G g h |g| g IN group_carrier (G:K group)}
        ==> left_coset G g' X IN {left_coset G g h |g| g IN group_carrier G} /\
            (@y. y IN left_coset G g (left_coset G g' X)) IN group_carrier G /\
            group_transfer_element G g (left_coset G g' X) IN h /\
            (@y. y IN left_coset G g' X) IN group_carrier G /\
            group_transfer_element G g' X IN h /\
            group_mul G (@y. y IN left_coset G g (left_coset G g' X))
                        (group_transfer_element G g (left_coset G g' X)) =
            group_mul G g (@y. y IN left_coset G g' X)`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g':K`; `X:K->bool`]
                  GROUP_TRANSFER_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`;
                   `left_coset G g' (X:K->bool)`] GROUP_TRANSFER_ELEMENT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. k IN h ==> (k:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_MUL THEN
    SUBGOAL_THEN
     `!X. X IN {left_coset G g h |g| g IN group_carrier (G:K group)}
          ==> (act:K->B->B) (@y. y IN left_coset G g (left_coset G g' X))
                ((f:(num->K)->B)(\i:num. group_transfer_element G g
                                 (left_coset G g' X)))
              IN group_carrier(FST(M:B group#(A->B->B))) /\
              act (@y. y IN left_coset G g (left_coset G g' X))
                (act (group_transfer_element G g (left_coset G g' X))
                     (f(\i:num. group_transfer_element G g' X)))
              IN group_carrier(FST M)`
    ASSUME_TAC THENL
     [X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `X:K->bool` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `group_transfer_element (G:K group) g'`))
          (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; pairwise] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[abelian_group]) THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g':K`] LEFT_COSETS_LEFT_MUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`FST(M:B group#(A->B->B))`; `left_coset (G:K group) g'`;
      `\Y:K->bool. (act:K->B->B) (@y. y IN left_coset G g Y)
                     ((f:(num->K)->B)(\i:num. group_transfer_element G g Y))`;
      `{left_coset G g h |g| g IN group_carrier (G:K group)}`]
     GROUP_SUM_IMAGE) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]);
    TRANS_TAC EQ_TRANS
     `group_sum (FST(M:B group#(A->B->B)))
       {left_coset G g h |g| g IN group_carrier (G:K group)}
       (\X. (act:K->B->B) g (act (@y. y IN left_coset G g' X)
                    ((f:(num->K)->B)(\i:num. group_transfer_element G
                                     g' X))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g':K`; `X:K->bool`]
                    GROUP_TRANSFER_ELEMENT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`;
                     `left_coset G g' (X:K->bool)`]
        GROUP_TRANSFER_ELEMENT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      TRANS_TAC EQ_TRANS
       `(act:K->B->B)
         (group_mul G (@y. y IN left_coset G g (left_coset G g' X))
                      (group_transfer_element G g (left_coset G g' X)))
         ((f:(num->K)->B)(\i:num. group_transfer_element G g' X))` THEN
      CONJ_TAC THENL [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
      `(act:K->B->B) g`;
      `{left_coset G g h |g| g IN group_carrier (G:K group)}`;
      `\X:K->bool. (act:K->B->B) (@y. y IN left_coset G g' X)
                     ((f:(num->K)->B)(\i:num. group_transfer_element G g' X))`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      ASM_SMT_TAC[group_module;
                    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
      REWRITE_TAC[o_DEF] THEN DISCH_THEN(ACCEPT_TAC o SYM)]]);;

let GROUP_CORESTRICTION_COBOUNDARIES_1 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h f.
        group_module r G M act /\ h subgroup_of G /\
        FINITE(group_cosets G h) /\
        f IN group_coboundaries (subgroup_generated G h) M act 1
        ==> group_corestriction_cochain_1 G h M act f IN
            group_coboundaries G M act 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {left_coset G g (h:K->bool) |g| g IN group_carrier G}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_LEFT_COSETS_GROUP_COSETS]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `!k. k IN h ==> (k:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `f IN group_coboundaries (subgroup_generated (G:K group) h)
                            (M:B group#(A->B->B)) (act:K->B->B) 1` THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `f:(num->K)->B`]
         GROUP_COBOUNDARIES_1) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[principal_crossed_homomorphisms; group_div; IN_IMAGE] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!k. k IN h
        ==> (f:(num->K)->B)(\i:num. k) =
            group_mul (FST(M:B group#(A->B->B))) ((act:K->B->B) k m)
                      (group_inv (FST M) m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `k:K` o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `f:(num->K)->B`]
         GROUP_CORESTRICTION_COCHAIN_1) THEN
  STRIP_TAC THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP GROUP_COBOUNDARIES_1 th]) o
    check (fun th -> concl th =
      `group_module r (G:K group) (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
  ASM_REWRITE_TAC[principal_crossed_homomorphisms; group_div; IN_IMAGE] THEN
  EXISTS_TAC `group_module_relative_norm (G:K group) h (M:B group#(A->B->B))
              (act:K->B->B) m` THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[group_module_relative_norm; GROUP_SUM]] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[group_module_relative_norm] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B)))
     {left_coset G g h |g| g IN group_carrier (G:K group)}
     (\X. group_mul (FST M) ((act:K->B->B) g (act (@g. g IN X) m))
                    (group_inv (FST M)
                     (act (@y. y IN left_coset G g X) m)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`; `X:K->bool`]
                  GROUP_TRANSFER_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(act:K->B->B) (@y. y IN left_coset G g X)
        (act (group_transfer_element G g X) m) =
      act g (act (@g. g IN X) m)`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(act:K->B->B) (group_mul G (@y. y IN left_coset G g X)
                                   (group_transfer_element G g X)) m` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!(H:B group) k (f:(K->bool)->B) g a b.
      group_sum H k (\i. group_mul H (f i) (g i)) =
      group_mul H (group_sum H k f) (group_sum H k g) /\
      group_sum H k f = a /\ group_sum H k g = b
      ==> group_sum H k (\i. group_mul H (f i) (g i)) = group_mul H a b`) THEN
  SUBGOAL_THEN
   `!X. X IN {left_coset G g h |g| g IN group_carrier (G:K group)}
        ==> (@g. g IN X) IN group_carrier G /\
            (@y. y IN left_coset G g X) IN group_carrier G`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`; `X:K->bool`]
                  GROUP_TRANSFER_ELEMENT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_MUL THEN
        ASM_SIMP_TAC[FINITE_RESTRICT; pairwise; GROUP_INV] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[abelian_group]) THEN
        REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `group_mul (FST(M:B group#(A->B->B)))`))
          (concl th) &&
        (let ls = snd(strip_forall(concl th)) in is_imp ls &&
         let c = rand ls in is_eq c && rand(lhs c) = rand(rator(rhs c))))) THEN
      ASM_SIMP_TAC[GROUP_INV];
    MP_TAC(ISPECL
         [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
          `(act:K->B->B) g`;
          `{left_coset G g h |g| g IN group_carrier (G:K group)}`;
          `\X:K->bool. (act:K->B->B) (@g. g IN X) m`]
         GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
          ASM_SMT_TAC[group_module;
                        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
          REWRITE_TAC[o_DEF] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`;
    `{left_coset G g h |g| g IN group_carrier (G:K group)}`;
    `\X:K->bool. (act:K->B->B) (@y. y IN left_coset G g X) m`]
   GROUP_SUM_INV) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; pairwise] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[abelian_group]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o BETA_RULE) THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`] LEFT_COSETS_LEFT_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`; `left_coset (G:K group) g`;
    `\X:K->bool. (act:K->B->B) (@y. y IN X) m`;
    `{left_coset G g h |g| g IN group_carrier (G:K group)}`]
   GROUP_SUM_IMAGE) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* The value of a 1-cocycle f at p^-1 s q, the shape of a transfer element:  *)
(* p f(p^-1 s q) = f(s) + s f(q) - f(p).                                     *)
let GROUP_COCYCLES_1_INV_MUL_MUL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) f s p q.
        group_module r G M act /\ f IN group_cocycles G M act 1 /\
        s IN group_carrier G /\ p IN group_carrier G /\ q IN group_carrier G
        ==> act p (f(\i:num. group_mul G (group_inv G p) (group_mul G s q))) =
            group_mul (FST M) (f(\i. s))
             (group_mul (FST M) (act s (f(\i. q)))
              (group_inv (FST M) (f(\i. p))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `f:(num->K)->B`] GROUP_COCYCLES_1_CROSSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `f:(num->K)->B`] GROUP_COCYCLES_1_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(M:B group#(A->B->B)))
        ==> (act:K->B->B) p (act (group_inv G p) y) = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `(act:K->B->B) (group_mul G p (group_inv G p)) y` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[GROUP_INV];
      ASM_SIMP_TAC[GROUP_MUL_RINV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:K->B->B) p ((f:(num->K)->B)(\i:num. group_inv G p)) =
    group_inv (FST(M:B group#(A->B->B))) (f(\i. p))`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_RINV_UNIQUE THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:K`; `group_inv G p:K`] o
      check (fun th -> can (find_term ((=) `group_mul (G:K group)`))
             (concl th) &&
                       is_forall(concl th) &&
                       length(fst(strip_forall(concl th))) = 2)) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV] THEN DISCH_THEN(K ALL_TAC) THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[abelian_group] o
      check (fun th -> concl th =
             `abelian_group(FST(M:B group#(A->B->B)))`)) THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(num->K)->B)(\i:num. group_inv G p) IN
    group_carrier(FST(M:B group#(A->B->B))) /\
    f(\i:num. s) IN group_carrier(FST M) /\
    f(\i:num. q) IN group_carrier(FST M) /\
    f(\i:num. p) IN group_carrier(FST M) /\
    (act:K->B->B) (group_inv G p) (f(\i:num. s)) IN group_carrier(FST M) /\
    act s (f(\i:num. q)) IN group_carrier(FST M) /\
    act (group_inv G p) (act s (f(\i:num. q))) IN group_carrier(FST M) /\
    group_mul (FST M) (act (group_inv G p) (f(\i:num. s)))
                      (act (group_inv G p) (act s (f(\i:num. q)))) IN
    group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN ASM_SMT_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ABELIAN_GROUP_MUL_AC]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

let GROUP_CORESTRICTION_RESTRICTION_1 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h f.
        group_module r G M act /\ h subgroup_of G /\
        FINITE(group_cosets G h) /\
        f IN group_cocycles G M act 1
        ==> ?m. m IN group_carrier(FST M) /\
                !g. g IN group_carrier G
                    ==> group_corestriction_cochain_1 G h M act
                         (RESTRICTION (group_tuples (subgroup_generated G h) 1)
                                      f) (\i. g) =
                        group_mul (FST M)
                         (group_pow (FST M) (f(\i. g))
                           (CARD(group_cosets G h)))
                         (group_div (FST M) (act g m) m)`,
  PURE_REWRITE_TAC[group_div] THEN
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
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `f:(num->K)->B`] GROUP_COCYCLES_1_CROSSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `group_sum (FST(M:B group#(A->B->B)))
               {left_coset G g h |g| g IN group_carrier (G:K group)}
               (\X. (f:(num->K)->B) (\i:num. @y. y IN X))` THEN
  CONJ_TAC THENL [REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`;
                 `RESTRICTION (group_tuples (subgroup_generated G h) 1)
                              (f:(num->K)->B)`]
         GROUP_CORESTRICTION_COCHAIN_1) THEN
  DISCH_THEN(MP_TAC o SPEC `g:K` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(M:B group#(A->B->B)))
     {left_coset G g h |g| g IN group_carrier (G:K group)}
     (\X. group_mul (FST M) ((f:(num->K)->B)(\i:num. g))
           (group_mul (FST M) ((act:K->B->B) g (f(\i:num. @y. y IN X)))
              (group_inv (FST M)
                (f(\i:num. @y. y IN left_coset G g X)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`; `X:K->bool`]
                  GROUP_TRANSFER_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; IN_GROUP_TUPLES;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[group_transfer_element] THEN
    MATCH_MP_TAC GROUP_COCYCLES_1_INV_MUL_MUL THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN {left_coset G g h |g| g IN group_carrier (G:K group)}
        ==> (f:(num->K)->B)(\i:num. @y. y IN X) IN
            group_carrier(FST(M:B group#(A->B->B))) /\
            f(\i:num. @y. y IN left_coset G g X) IN group_carrier(FST M) /\
            (act:K->B->B) g (f(\i:num. @y. y IN X)) IN group_carrier(FST M) /\
            group_inv (FST M) (f(\i:num. @y. y IN left_coset G g X)) IN
            group_carrier(FST M) /\
            group_mul (FST M) (act g (f(\i:num. @y. y IN X)))
             (group_inv (FST M) (f(\i:num. @y. y IN left_coset G g X))) IN
            group_carrier(FST M)`
  ASSUME_TAC THENL
   [X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`; `X:K->bool`]
                  GROUP_TRANSFER_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN ASM_SMT_TAC[GROUP_INV; GROUP_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!(H:B group) k (f:(K->bool)->B) g a b.
      group_sum H k (\i. group_mul H (f i) (g i)) =
      group_mul H (group_sum H k f) (group_sum H k g) /\
      group_sum H k f = a /\ group_sum H k g = b
      ==> group_sum H k (\i. group_mul H (f i) (g i)) = group_mul H a b`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_MUL THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; pairwise] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[abelian_group]) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC GROUP_SUM_CONST THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC(MESON[]
     `!(H:B group) k (f:(K->bool)->B) g a b.
        group_sum H k (\i. group_mul H (f i) (g i)) =
        group_mul H (group_sum H k f) (group_sum H k g) /\
        group_sum H k f = a /\ group_sum H k g = b
        ==> group_sum H k (\i. group_mul H (f i) (g i)) =
            group_mul H a b`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_MUL THEN
      ASM_SIMP_TAC[FINITE_RESTRICT; pairwise] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[abelian_group]) THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
        `(act:K->B->B) g`;
        `{left_coset G g h |g| g IN group_carrier (G:K group)}`;
        `\X:K->bool. (f:(num->K)->B)(\i:num. @y. y IN X)`]
       GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
        ASM_SMT_TAC[group_module;
                      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
        REWRITE_TAC[o_DEF] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
      MP_TAC(ISPECL
       [`FST(M:B group#(A->B->B))`;
        `{left_coset G g h |g| g IN group_carrier (G:K group)}`;
        `\X:K->bool. (f:(num->K)->B)(\i:num. @y. y IN left_coset G g X)`]
       GROUP_SUM_INV) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_RESTRICT; pairwise] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[abelian_group]) THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o BETA_RULE) THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `g:K`]
        LEFT_COSETS_LEFT_MUL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`FST(M:B group#(A->B->B))`; `left_coset (G:K group) g`;
        `\X:K->bool. (f:(num->K)->B)(\i:num. @y. y IN X)`;
        `{left_coset G g h |g| g IN group_carrier (G:K group)}`]
       GROUP_SUM_IMAGE) THEN
      ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])]]);;

let MODULE_HOMOMORPHISM_GROUP_CORESTRICTION_COCHAIN_1 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h.
        group_module r G M act /\ h subgroup_of G /\
        FINITE(group_cosets G h)
        ==> module_homomorphism r
             (group_cochains (subgroup_generated G h) M 1,
              group_cochains G M 1)
             (group_corestriction_cochain_1 G h M act)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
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
  MP_TAC(ISPECL [`G:K group`; `(V:B group,e:A->B->B)`;
                 `act:K->B->B`; `h:K->bool`]
        GROUP_CORESTRICTION_COCHAIN_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; GSYM CONJ_ASSOC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated (G:K group) h`;
                 `(V:B group,e:A->B->B)`; `1`] GROUP_COCHAINS) THEN
  MP_TAC(ISPECL [`G:K group`; `(V:B group,e:A->B->B)`; `1`]
                GROUP_COCHAINS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; FST; SND] THEN
  REWRITE_TAC[group_corestriction_cochain_1; RESTRICTION_EXTENSION; FST] THEN
  SUBGOAL_THEN
   `!t X. t IN group_tuples G 1 /\
          X IN {left_coset G g h |g| g IN group_carrier (G:K group)}
          ==> (@y. y IN left_coset G (t 0) X) IN group_carrier G /\
              (\i:num. group_transfer_element G (t 0) X) IN
              group_tuples (subgroup_generated G h) 1`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `(t:num->K) 0`; `X:K->bool`]
                  GROUP_TRANSFER_ELEMENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[IN_GROUP_TUPLES; ARITH_RULE `0 < 1`];
      STRIP_TAC THEN
      ASM_SIMP_TAC[IN_GROUP_TUPLES; CARRIER_SUBGROUP_GENERATED_SUBGROUP]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:(num->K)->B`; `d:(num->K)->B`] THEN STRIP_TAC THEN
    X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    TRANS_TAC EQ_TRANS
     `group_sum V {left_coset G g h |g| g IN group_carrier (G:K group)}
       (\X. group_mul V
             ((act:K->B->B) (@y. y IN left_coset G (t 0) X)
               ((c:(num->K)->B) (\i:num. group_transfer_element G (t 0) X)))
             (act (@y. y IN left_coset G (t 0) X)
               ((d:(num->K)->B)
                (\i:num. group_transfer_element G (t 0) X))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION];
      MATCH_MP_TAC GROUP_SUM_MUL THEN
      ASM_SIMP_TAC[FINITE_RESTRICT; pairwise] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[abelian_group]) THEN
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `group_mul (V:B group)`)) (concl th) &&
        (let ls = snd(strip_forall(concl th)) in is_imp ls &&
         let c = rand ls in is_eq c && rand(lhs c) = rand(rator(rhs c))))) THEN
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`a:A`; `c:(num->K)->B`] THEN STRIP_TAC THEN
    X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    TRANS_TAC EQ_TRANS
     `group_sum V {left_coset G g h |g| g IN group_carrier (G:K group)}
       (\X. (e:A->B->B) a
             ((act:K->B->B) (@y. y IN left_coset G (t 0) X)
               ((c:(num->K)->B)
                (\i:num. group_transfer_element G (t 0) X))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION];
      MP_TAC(ISPECL
       [`V:B group`; `V:B group`; `(e:A->B->B) a`;
        `{left_coset G g h |g| g IN group_carrier (G:K group)}`;
        `\X:K->bool. (act:K->B->B) (@y. y IN left_coset G (t 0) X)
                       ((c:(num->K)->B)
                        (\i:num. group_transfer_element G (t 0) X))`]
       GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_HOMOMORPHISM; SUBSET;
                     FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[MODULE_SMUL; MODULE_SMUL_MUL];
        REWRITE_TAC[o_DEF] THEN DISCH_THEN(ACCEPT_TAC o SYM)]]]);;

let group_cohomology_corestriction_1 = new_definition
 `group_cohomology_corestriction_1 (G:K group) h (M:B group#(A->B->B))
                                   (act:K->B->B) (x:((num->K)->B)->bool) =
        group_cohomology_class G M act 1
         (group_corestriction_cochain_1 G h M act (@c. c IN x))`;;

let GROUP_COHOMOLOGY_CORESTRICTION_1 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h.
        group_module r G M act /\ h subgroup_of G /\
        FINITE(group_cosets G h)
        ==> module_homomorphism r
             (group_cohomology (subgroup_generated G h) M act 1,
              group_cohomology G M act 1)
             (group_cohomology_corestriction_1 G h M act) /\
            !c. c IN group_cocycles (subgroup_generated G h) M act 1
                ==> group_cohomology_corestriction_1 G h M act
                     (group_cohomology_class (subgroup_generated G h) M act 1
                       c) =
                    group_cohomology_class G M act 1
                     (group_corestriction_cochain_1 G h M act c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `h:K->bool` o
              MATCH_MP GROUP_MODULE_SUBGROUP_GENERATED) THEN
  SUBGOAL_THEN
   `group_cohomology_corestriction_1 (G:K group) h (M:B group#(A->B->B))
                                     (act:K->B->B) =
    \x. group_cohomology_class G M act 1
         (group_corestriction_cochain_1 G h M act (@c:(num->K)->B. c IN x))`
  SUBST1_TAC THENL
  [REWRITE_TAC[FUN_EQ_THM; group_cohomology_corestriction_1]; ALL_TAC] THEN
  REWRITE_TAC[group_cohomology; module_on; GROUP_COHOMOLOGY_CLASS_ALT] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subgroup_generated
      (FST(group_cochains (subgroup_generated (G:K group) h)
                          (M:B group#(A->B->B)) 1))
      (group_cocycles (subgroup_generated G h) M (act:K->B->B) 1)`;
    `SND(group_cochains (subgroup_generated (G:K group) h)
                        (M:B group#(A->B->B)) 1)`;
    `group_coboundaries (subgroup_generated (G:K group) h)
                        (M:B group#(A->B->B)) (act:K->B->B) 1`;
    `subgroup_generated (FST(group_cochains (G:K group) (M:B group#(A->B->B))
                                            1))
                        (group_cocycles G M (act:K->B->B) 1)`;
    `SND(group_cochains (G:K group) (M:B group#(A->B->B)) 1)`;
    `group_coboundaries (G:K group) (M:B group#(A->B->B)) (act:K->B->B) 1`;
    `group_corestriction_cochain_1 (G:K group) h (M:B group#(A->B->B))
                                   (act:K->B->B)`]
   MODULE_HOMOMORPHISM_QUOTIENT_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1`]
                SUBGROUP_GROUP_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REWRITE_RULE[module_on]
      SUBMODULE_GROUP_COBOUNDARIES_COCYCLES] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`;
        `(subgroup_generated
           (FST(group_cochains (subgroup_generated (G:K group) h)
                               (M:B group#(A->B->B)) 1))
           (group_cocycles (subgroup_generated G h) M (act:K->B->B) 1),
          SND(group_cochains (subgroup_generated (G:K group) h)
                             (M:B group#(A->B->B)) 1))`;
        `group_cochains (G:K group) (M:B group#(A->B->B)) 1`;
        `group_cocycles (G:K group) (M:B group#(A->B->B)) (act:K->B->B) 1`;
        `group_corestriction_cochain_1 (G:K group) h (M:B group#(A->B->B))
                                       (act:K->B->B)`]
       (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC
          (REWRITE_RULE[module_on] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_CORESTRICTION_COCHAIN_1 THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET;
                     FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[GROUP_CORESTRICTION_COCYCLES_1]];
      ASM_SMT_TAC[GROUP_CORESTRICTION_COBOUNDARIES_1]];
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]]);;

let GROUP_COHOMOLOGY_CORESTRICTION_RESTRICTION_1 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h x.
        group_module r G M act /\ h subgroup_of G /\
        FINITE(group_cosets G h) /\
        x IN group_carrier(FST(group_cohomology G M act 1))
        ==> (group_cohomology_corestriction_1 G h M act o
             group_cohomology_restriction G h M act 1) x =
            group_pow (FST(group_cohomology G M act 1)) x
                      (CARD(group_cosets G h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  UNDISCH_TAC
   `x IN group_carrier(FST(group_cohomology (G:K group)
          (M:B group#(A->B->B)) (act:K->B->B) 1))` THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->K)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN
   `(c:(num->K)->B) IN group_carrier(FST(group_cochains G
                         (M:B group#(A->B->B)) 1))`
  ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_COCYCLES_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (group_tuples (subgroup_generated G h) 1) (c:(num->K)->B) IN
    group_cocycles (subgroup_generated G h) (M:B group#(A->B->B))
                   (act:K->B->B) 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`;
                   `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                   `M:B group#(A->B->B)`; `act:K->B->B`;
                   `\x:K. x`; `\x:B. x`; `1`; `c:(num->K)->B`]
                  GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES) THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                 GROUP_HOMOMORPHISM_INCLUSION; MODULE_HOMOMORPHISM_ID] THEN
    REWRITE_TAC[group_compatible_cochain_map; o_DEF; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `1`]
                GROUP_COHOMOLOGY_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c:(num->K)->B` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`]
                GROUP_COHOMOLOGY_CORESTRICTION_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `RESTRICTION (group_tuples (subgroup_generated G h) 1)
                (c:(num->K)->B)` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `1`; `c:(num->K)->B`;
                 `CARD(group_cosets (G:K group) h)`]
                GROUP_COHOMOLOGY_CLASS_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`;
                 `RESTRICTION (group_tuples (subgroup_generated G h) 1)
                              (c:(num->K)->B)`]
                GROUP_CORESTRICTION_COCHAIN_1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_corestriction_cochain_1 G h (M:B group#(A->B->B)) (act:K->B->B)
     (RESTRICTION (group_tuples (subgroup_generated G h) 1)
                  (c:(num->K)->B)) IN
    group_cocycles G M act 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_CORESTRICTION_COCYCLES_1 THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `1` o MATCH_MP GROUP_COHOMOLOGY_CLASS_CLAUSES) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(fun th -> W(fun (asl,w) ->
    MP_TAC(PART_MATCH (lhand o rand) th w))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `c:(num->K)->B`]
                GROUP_CORESTRICTION_RESTRICTION_1) THEN
  ASM_REWRITE_TAC[group_div] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC GROUP_COBOUNDARIES_1_POINTWISE THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `m:B`] THEN
  ASM_SIMP_TAC[group_div; GROUP_MUL; GROUP_INV; GROUP_POW] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `1`;
                 `c:(num->K)->B`; `CARD(group_cosets (G:K group) h)`]
                GROUP_COCHAINS_POW) THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `1`]
                GROUP_COCHAINS) THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; IN_GROUP_TUPLES] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `c:(num->K)->B`] GROUP_COCYCLES_1_CROSSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p b. p IN group_carrier(FST(M:B group#(A->B->B))) /\
          b IN group_carrier(FST M)
          ==> group_mul (FST M) (group_mul (FST M) p b) (group_inv (FST M) p) =
              b`
  (fun th -> ASM_SIMP_TAC[th; GROUP_POW; GROUP_MUL; GROUP_INV]) THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV] THEN
  SUBGOAL_THEN
   `group_mul (FST(M:B group#(A->B->B))) b (group_inv (FST M) p) =
    group_mul (FST M) (group_inv (FST M) p) b`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[abelian_group; GROUP_INV];
    ASM_SIMP_TAC[GROUP_MUL_RINV_CANCEL]]);;

(* ------------------------------------------------------------------------- *)
(* Finite groups: the order of G annihilates H^n(G,M) for n >= 1, proved by  *)
(* averaging. For a cocycle f of degree m + 1, let w be the m-cochain that   *)
(* sends t to the sum over g in G of f(t_0,...,t_(m-1),g). Summing the       *)
(* cocycle identity for (t_0,...,t_m,g) over g gives d w = (-1)^(m+1) |G| f, *)
(* so that |G| f is a coboundary. When multiplication by |G| is an           *)
(* automorphism of M, in particular when |G| is a unit of r, H^n(G,M) is     *)
(* trivial for n >= 1. The cohomology of a trivial group is trivial in       *)
(* positive degrees, and so restriction to a normal subgroup after inflation *)
(* is zero there.                                                            *)
(* ------------------------------------------------------------------------- *)

let GROUP_COCHAINS_AVERAGE = prove
 (`!G (M:B group#(A->B->B)) m f.
        f IN group_carrier(FST(group_cochains G M (SUC m)))
        ==> RESTRICTION (group_tuples G m)
             (\t. group_sum (FST M) (group_carrier G)
                   (\g:K. f(\i:num. if i = m then g else t i)))
            IN group_carrier(FST(group_cochains G M m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  UNDISCH_TAC
   `f IN group_carrier(FST(group_cochains (G:K group)
                            (M:B group#(A->B->B)) (SUC m)))` THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  STRIP_TAC THEN MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN
  REWRITE_TAC[GROUP_SUM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN
  DISCH_TAC THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let GROUP_SUM_GROUP_TUPLE_MERGE_UPDATE = prove
 (`!G (M:B group#(A->B->B)) m f (t:num->K) k.
        abelian_group(FST M) /\
        f IN group_carrier(FST(group_cochains G M (SUC m))) /\
        t IN group_tuples G (SUC m) /\ k <= m
        ==> group_sum (FST M) (group_carrier G)
             (\g. f(group_tuple_merge G k
                     (\i. if i = SUC m then g else t i))) =
            group_sum (FST M) (group_carrier G)
             (\g. f(\i. if i = m then g else group_tuple_merge G k t i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `f IN group_carrier(FST(group_cochains (G:K group)
                            (M:B group#(A->B->B)) (SUC m)))` THEN
  REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  STRIP_TAC THEN ASM_CASES_TAC `k:num = m` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
       (\g. (f:(num->K)->B)
             (\i:num. if i = m then group_mul G ((t:num->K) m) g
              else t i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      SIMP_TAC[GROUP_TUPLE_MERGE_UPDATE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:K group`; `FST(M:B group#(A->B->B))`; `(t:num->K) m`;
                   `\g:K. (f:(num->K)->B)(\i:num. if i = m then g else t i)`]
                  GROUP_SUM_LEFT_TRANSLATE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(t:num->K) IN group_tuples G (SUC m)` THEN
      REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[group_tuple_merge] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `k < (m:num)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_TUPLE_MERGE_UPDATE]]);;

let GROUP_COBOUNDARY_AVERAGE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) m f t.
        group_module r G M act /\ FINITE(group_carrier G) /\
        f IN group_cocycles G M act (SUC m) /\ t IN group_tuples G (SUC m)
        ==> group_mul (FST M)
             (group_coboundary G M act m
               (RESTRICTION (group_tuples G m)
                 (\t. group_sum (FST M) (group_carrier G)
                       (\g. f(\i:num. if i = m then g else t i)))) t)
             (group_pow (FST M)
               (if EVEN(SUC m) then group_inv (FST M) (f t) else f t)
               (CARD(group_carrier G))) =
            group_id(FST M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  UNDISCH_TAC
   `f IN group_cocycles (G:K group) (M:B group#(A->B->B)) (act:K->B->B)
                        (SUC m)` THEN
  REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`;
                 `SUC(SUC m)`] GROUP_COCHAINS) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(!s. s IN group_tuples G (SUC m)
         ==> (f:(num->K)->B) s IN group_carrier(FST(M:B group#(A->B->B)))) /\
    (!s s'. (!i. i < SUC m ==> s i = s' i) ==> f s = f s')`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `f IN group_carrier(FST(group_cochains (G:K group)
                              (M:B group#(A->B->B)) (SUC m)))` THEN
    REWRITE_TAC[IN_GROUP_COCHAINS] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[GROUP_TUPLES_SUC] o
    check (fun th -> concl th = `(t:num->K) IN group_tuples G (SUC m)`)) THEN
  SUBGOAL_THEN
   `(!g. g IN group_carrier G
         ==> (f:(num->K)->B)(\i:num. if i = m then g else
                             ((t:num->K) o SUC) i) IN
             group_carrier(FST(M:B group#(A->B->B)))) /\
    (!g k. g IN group_carrier G
           ==> f(group_tuple_merge G k
                 (\i:num. if i = SUC m then g else (t:num->K) i)) IN
             group_carrier(FST(M:B group#(A->B->B))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THENL
     [MATCH_MP_TAC GROUP_TUPLES_UPDATE THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC GROUP_TUPLE_MERGE_IN_GROUP_TUPLES THEN
      MATCH_MP_TAC GROUP_TUPLES_UPDATE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> group_mul (FST(M:B group#(A->B->B)))
          ((act:K->B->B) (t 0)
           ((f:(num->K)->B)
            (\i:num. if i = m then g else ((t:num->K) o SUC) i)))
          (group_sum (FST(M:B group#(A->B->B))) (0..SUC m)
           (\k. if EVEN k then group_inv (FST(M:B group#(A->B->B)))
            ((f:(num->K)->B)(group_tuple_merge G k
                             (\i:num. if i = SUC m then g else (t:num->K) i)))
            else f(group_tuple_merge G k
                   (\i:num. if i = SUC m then g else (t:num->K) i)))) =
          group_id(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\i:num. if i = SUC m then g else (t:num->K) i) IN
                  group_tuples G (SUC(SUC m))` ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_TUPLES_UPDATE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM
                  `(\i:num. if i = SUC m then g else (t:num->K) i)` o check
                  (is_eq o concl)) THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_COBOUNDARY_APPLY; GROUP_TUPLE_MERGE_UPDATE;
                 ARITH_RULE `~(0 = SUC m)`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_COBOUNDARY_APPLY; RESTRICTION;
               GROUP_TUPLE_MERGE_IN_GROUP_TUPLES] THEN
  SUBGOAL_THEN
   `group_mul (FST(M:B group#(A->B->B)))
    ((act:K->B->B) (t 0)
     (group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
      (\g. (f:(num->K)->B)
           (\i:num. if i = m then g else ((t:num->K) o SUC) i))))
     (group_mul (FST(M:B group#(A->B->B)))
      (group_pow (FST(M:B group#(A->B->B)))
       (if EVEN(SUC m) then group_inv (FST(M:B group#(A->B->B)))
        ((f:(num->K)->B) t) else f t) (CARD(group_carrier(G:K group))))
      (group_sum (FST(M:B group#(A->B->B))) (0..m)
       (\k. if EVEN k then group_inv (FST(M:B group#(A->B->B)))
        (group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
         (\g. (f:(num->K)->B)
              (\i:num. if i = m then g else group_tuple_merge G k
                              (t:num->K) i))) else group_sum
        (FST(M:B group#(A->B->B))) (group_carrier G)
        (\g. (f:(num->K)->B)(\i:num. if i = m then g else group_tuple_merge G k
                             (t:num->K) i))))) =
    group_id(FST(M:B group#(A->B->B)))`
  MP_TAC THENL
   [SUBGOAL_THEN
     `group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
      (\g. group_mul (FST(M:B group#(A->B->B)))
       ((act:K->B->B) (t 0)
        ((f:(num->K)->B)(\i:num. if i = m then g else ((t:num->K) o SUC) i)))
       (group_sum (FST(M:B group#(A->B->B))) (0..SUC m)
        (\k. if EVEN k then group_inv (FST(M:B group#(A->B->B)))
         ((f:(num->K)->B)(group_tuple_merge G k
                          (\i:num. if i = SUC m then g else (t:num->K) i)))
         else f(group_tuple_merge G k
                (\i:num. if i = SUC m then g else (t:num->K) i))))) =
      group_id(FST(M:B group#(A->B->B)))`
    MP_TAC THENL
     [TRANS_TAC EQ_TRANS
      `group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
       (\g:K. group_id(FST(M:B group#(A->B->B))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
        REWRITE_TAC[GROUP_SUM_ID]];
      ALL_TAC] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_MUL
                              (lhand(lhand w)))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_SUM; GROUP_TUPLES_UPDATE];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN BINOP_TAC THENL
     [MP_TAC(ISPECL
       [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
        `(act:K->B->B) (t 0)`; `group_carrier(G:K group)`;
        `\g:K. (f:(num->K)->B)(\i:num. if i = m then g else
                               ((t:num->K) o SUC) i)`]
       GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_TUPLES_UPDATE] THEN
        ASM_SMT_TAC[group_module;
                      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
        REWRITE_TAC[o_DEF] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`;
                   `group_carrier(G:K group)`; `0..SUC m`;
                   `\g:K k:num. if EVEN k then group_inv
                    (FST(M:B group#(A->B->B)))
                    ((f:(num->K)->B)(group_tuple_merge G k
                                     (\i:num. if i = SUC m then g else
                                      (t:num->K) i))) else
                    f(group_tuple_merge G k
                      (\i:num. if i = SUC m then g else (t:num->K) i))`]
                     ABELIAN_GROUP_SUM_SWAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_TUPLES_UPDATE;
                   GROUP_TUPLE_MERGE_IN_GROUP_TUPLES];
      DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
    REWRITE_TAC[NUMSEG_CLAUSES; LE_0] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT; FINITE_NUMSEG;
                 GROUP_SUM; IN_NUMSEG; ARITH_RULE `~(SUC m <= m)`] THEN
    BINOP_TAC THENL
     [TRANS_TAC EQ_TRANS
      `group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
       (\g:K. (if EVEN(SUC m) then group_inv (FST(M:B group#(A->B->B)))
               ((f:(num->K)->B) t) else f t))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `(f:(num->K)->B)(group_tuple_merge G (SUC m)
                          (\i:num. if i = SUC m then g else
                           (t:num->K) i)) = f t`
        (fun th -> REWRITE_TAC[th]) THEN
        FIRST_ASSUM MATCH_MP_TAC THEN SIMP_TAC[GROUP_TUPLE_MERGE_UPDATE];
        MATCH_MP_TAC GROUP_SUM_CONST THEN ASM_REWRITE_TAC[] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV]];
      ALL_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `m:num`;
                   `f:(num->K)->B`; `t:num->K`; `k:num`]
                  GROUP_SUM_GROUP_TUPLE_MERGE_UPDATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `group_carrier(G:K group)`;
                   `\g:K. (f:(num->K)->B)(group_tuple_merge G k
                                          (\i:num. if i = SUC m then g else
                                           (t:num->K) i))`]
                  ABELIAN_GROUP_SUM_INV) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_TUPLES_UPDATE;
                   GROUP_TUPLE_MERGE_IN_GROUP_TUPLES];
      DISCH_THEN(SUBST1_TAC o BETA_RULE) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:K->B->B) (t 0)
    (group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
     (\g. (f:(num->K)->B)(\i:num. if i = m then g else ((t:num->K) o SUC)
                          i))) IN group_carrier(FST(M:B group#(A->B->B))) /\
    group_pow (FST(M:B group#(A->B->B)))
      (if EVEN(SUC m) then group_inv (FST(M:B group#(A->B->B)))
       ((f:(num->K)->B) t) else f t) (CARD(group_carrier(G:K group))) IN
      group_carrier(FST(M:B group#(A->B->B))) /\
    group_sum (FST(M:B group#(A->B->B))) (0..m)
      (\k. if EVEN k then group_inv (FST(M:B group#(A->B->B)))
       (group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
        (\g. (f:(num->K)->B)(\i:num. if i = m then g else group_tuple_merge G k
                             (t:num->K) i))) else group_sum
       (FST(M:B group#(A->B->B))) (group_carrier G)
       (\g. (f:(num->K)->B)(\i:num. if i = m then g else group_tuple_merge G k
                            (t:num->K) i))) IN
      group_carrier(FST(M:B group#(A->B->B)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_SUM] THEN MATCH_MP_TAC GROUP_POW THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC] THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[abelian_group]);;

let GROUP_COCYCLES_POW_CARD = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) m f.
        group_module r G M act /\ FINITE(group_carrier G) /\
        f IN group_cocycles G M act (SUC m)
        ==> ?w. w IN group_carrier(FST(group_cochains G M m)) /\
                group_pow (FST(group_cochains G M (SUC m))) f
                          (CARD(group_carrier G)) =
                group_coboundary G M act m w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:(num->K)->B) IN
    group_carrier(FST(group_cochains G (M:B group#(A->B->B)) (SUC m)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `f IN group_cocycles (G:K group) (M:B group#(A->B->B)) (act:K->B->B)
                          (SUC m)` THEN
    SIMP_TAC[group_cocycles; group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c t. c IN group_carrier(FST(group_cochains G (M:B group#(A->B->B))
                                                (SUC m))) /\
          t IN group_tuples G (SUC m)
          ==> (c:(num->K)->B) t IN group_carrier(FST M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GROUP_COCHAINS] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = RESTRICTION (group_tuples G m)
         (\t. group_sum (FST(M:B group#(A->B->B))) (group_carrier G)
               (\g. (f:(num->K)->B)(\i:num. if i = m then g else t i)))` THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `m:num`;
                 `f:(num->K)->B`] GROUP_COCHAINS_AVERAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `m:num`; `f:(num->K)->B`]
                GROUP_COBOUNDARY_AVERAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (FST(group_cochains G (M:B group#(A->B->B)) m),
      FST(group_cochains G M (SUC m)))
     (group_coboundary G M (act:K->B->B) m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
    EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_GROUP_COBOUNDARY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_coboundary G M (act:K->B->B) m w IN
    group_carrier(FST(group_cochains G (M:B group#(A->B->B)) (SUC m)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_COBOUNDARY_IN_GROUP_COCHAINS THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `if EVEN(SUC m) then w:(num->K)->B
    else group_inv (FST(group_cochains G (M:B group#(A->B->B)) m)) w` THEN
  CONJ_TAC THENL [COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_COCHAINS_EQ THEN
  MAP_EVERY EXISTS_TAC [`G:K group`; `M:B group#(A->B->B)`; `SUC m`] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_COBOUNDARY_IN_GROUP_COCHAINS THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `SUC m`;
                 `f:(num->K)->B`; `CARD(group_carrier(G:K group))`]
                GROUP_COCHAINS_POW) THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num->K` o check (fun th ->
    can (find_term ((=) `group_coboundary (G:K group) (M:B group#(A->B->B))
                          (act:K->B->B) m w`)) (concl th) &&
    is_forall(concl th))) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THENL
   [MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`;
                   `group_coboundary G (M:B group#(A->B->B))
                                     (act:K->B->B) m w t`;
                   `group_pow (FST(M:B group#(A->B->B)))
                      (group_inv (FST M) ((f:(num->K)->B) t))
                      (CARD(group_carrier(G:K group)))`]
                  GROUP_RINV_UNIQUE) THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_INV; GROUP_INV_POW; GROUP_INV_INV];
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_INV th]) THEN
    MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`;
                   `SUC m`] GROUP_COCHAINS) THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_LINV_UNIQUE THEN ASM_SIMP_TAC[GROUP_POW]]);;

let GROUP_COHOMOLOGY_POW_CARD = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n x.
        group_module r G M act /\ FINITE(group_carrier G) /\ ~(n = 0) /\
        x IN group_carrier(FST(group_cohomology G M act n))
        ==> group_pow (FST(group_cohomology G M act n)) x
                      (CARD(group_carrier G)) =
            group_id(FST(group_cohomology G M act n))`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[NOT_SUC] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `x IN group_carrier(FST(group_cohomology (G:K group)
          (M:B group#(A->B->B)) (act:K->B->B) (SUC m)))` THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->K)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `SUC m`; `c:(num->K)->B`;
                 `CARD(group_carrier(G:K group))`]
                GROUP_COHOMOLOGY_CLASS_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `SUC m` o
              MATCH_MP GROUP_COHOMOLOGY_CLASS_CLAUSES) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `m:num`; `c:(num->K)->B`]
                GROUP_COCYCLES_POW_CARD) THEN
  ASM_REWRITE_TAC[group_coboundaries; group_image; IN_IMAGE] THEN
  MESON_TAC[]);;

let TRIVIAL_GROUP_COHOMOLOGY_POWERING = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n.
        group_module r G M act /\ FINITE(group_carrier G) /\ ~(n = 0) /\
        group_isomorphism (FST M,FST M)
                          (\x. group_pow (FST M) x (CARD(group_carrier G)))
        ==> trivial_group(FST(group_cohomology G M act n))`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[NOT_SUC] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:B->B` STRIP_ASSUME_TAC o BETA_RULE o
    REWRITE_RULE[group_isomorphism; group_isomorphisms; group_homomorphism;
                 SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[trivial_group] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_SING] THEN X_GEN_TAC `x:((num->K)->B)->bool` THEN
  EQ_TAC THENL [ALL_TAC; SIMP_TAC[GROUP_ID]] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->K)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `SUC m` o
              MATCH_MP GROUP_COHOMOLOGY_CLASS_CLAUSES) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `m:num`; `c:(num->K)->B`]
                GROUP_COCYCLES_POW_CARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(num->K)->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(c:(num->K)->B) IN
    group_carrier(FST(group_cochains (G:K group)
                      (M:B group#(A->B->B)) (SUC m)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `c IN group_cocycles (G:K group) (M:B group#(A->B->B)) (act:K->B->B)
                          (SUC m)` THEN
    SIMP_TAC[group_cocycles; group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k (e:(num->K)->B) t.
        e IN group_carrier(FST(group_cochains (G:K group)
                               (M:B group#(A->B->B)) k)) /\
        t IN group_tuples G k
        ==> e t IN group_carrier(FST M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GROUP_COCHAINS] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `w' = RESTRICTION (group_tuples G m)
              (\t. (q:B->B)((w:(num->K)->B) t))` THEN
  SUBGOAL_THEN
   `(w':(num->K)->B) IN
    group_carrier(FST(group_cochains (G:K group) (M:B group#(A->B->B)) m))`
  ASSUME_TAC THENL
   [EXPAND_TAC "w'" THEN
    REWRITE_TAC[IN_GROUP_COCHAINS] THEN
    MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      UNDISCH_TAC
       `(w:(num->K)->B) IN
        group_carrier(FST(group_cochains (G:K group)
                          (M:B group#(A->B->B)) m))` THEN
      REWRITE_TAC[IN_GROUP_COCHAINS] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (FST(group_cochains (G:K group) (M:B group#(A->B->B)) m),
      FST(group_cochains G M (SUC m)))
     (group_coboundary G M (act:K->B->B) m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
    EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_GROUP_COBOUNDARY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (FST(group_cochains (G:K group) (M:B group#(A->B->B)) m)) w'
              (CARD(group_carrier(G:K group))) = w`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_COCHAINS_EQ THEN
    MAP_EVERY EXISTS_TAC [`G:K group`; `M:B group#(A->B->B)`; `m:num`] THEN
    ASM_SIMP_TAC[GROUP_POW] THEN X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `m:num`;
                   `w':(num->K)->B`; `CARD(group_carrier(G:K group))`]
                  GROUP_COCHAINS_POW) THEN
    DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "w'" THEN REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `(w:(num->K)->B) t IN group_carrier(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_coboundary G M (act:K->B->B) m w' IN
    group_carrier(FST(group_cochains (G:K group)
                      (M:B group#(A->B->B)) (SUC m)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_COBOUNDARY_IN_GROUP_COCHAINS THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `c = group_coboundary G (M:B group#(A->B->B)) (act:K->B->B) m w'`
  SUBST1_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[group_coboundaries; group_image; IN_IMAGE] THEN
    EXISTS_TAC `w':(num->K)->B` THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `group_pow (FST(group_cochains (G:K group) (M:B group#(A->B->B)) (SUC m))) c
              (CARD(group_carrier(G:K group))) =
    group_pow (FST(group_cochains G M (SUC m)))
              (group_coboundary G M (act:K->B->B) m w')
              (CARD(group_carrier G))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      can (find_term ((=) `w':(num->K)->B`)) (concl th) &&
      is_eq(concl th) && rhs(concl th) = `w:(num->K)->B`)) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `SUC m`;
                 `c:(num->K)->B`; `CARD(group_carrier(G:K group))`]
                GROUP_COCHAINS_POW) THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `SUC m`;
                 `group_coboundary G (M:B group#(A->B->B)) (act:K->B->B) m w'`;
                 `CARD(group_carrier(G:K group))`]
                GROUP_COCHAINS_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN DISCH_TAC THEN
  MATCH_MP_TAC GROUP_COCHAINS_EQ THEN
  MAP_EVERY EXISTS_TAC [`G:K group`; `M:B group#(A->B->B)`; `SUC m`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num->K` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `q:B->B`) THEN ASM_SIMP_TAC[]);;

let TRIVIAL_GROUP_COHOMOLOGY_UNIT_CARD = prove
 (`!(r:A ring) (G:K group) (M:B group#(A->B->B)) (act:K->B->B) n.
        FINITE(group_carrier G) /\
        ring_unit r (ring_of_num r (CARD(group_carrier G))) /\
        group_module r G M act /\ ~(n = 0)
        ==> trivial_group(FST(group_cohomology G M act n))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TRIVIAL_GROUP_COHOMOLOGY_POWERING THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION) THEN
  MATCH_MP_TAC GROUP_ISOMORPHISM_EQ THEN
  EXISTS_TAC `SND(M:B group#(A->B->B))
                (ring_of_num r (CARD(group_carrier(G:K group))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`]
     GROUP_ISOMORPHISM_MODULE_SMUL_UNIT)) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`]
     MODULE_OF_NUM_SMUL)) THEN
    ASM_SIMP_TAC[]]);;

(* Since |G| annihilates H^n, a trivial group has trivial H^n for n >= 1.    *)
(* For N normal in G, restriction to N after inflation from G/N is the map   *)
(* of the compatible pair along N -> G -> G/N, which factors through the     *)
(* trivial subgroup of G/N; so it is zero in every degree n >= 1.            *)
let TRIVIAL_GROUP_COHOMOLOGY_TRIVIAL_GROUP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n.
        group_module r G M act /\ trivial_group G /\ ~(n = 0)
        ==> trivial_group(FST(group_cohomology G M act n))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[TRIVIAL_GROUP_ALT] THEN
  EXISTS_TAC `group_id(FST(group_cohomology G (M:B group#(A->B->B))
                                            (act:K->B->B) n))` THEN
  REWRITE_TAC[SUBSET; IN_SING] THEN X_GEN_TAC `x:((num->K)->B)->bool` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `n:num`; `x:((num->K)->B)->bool`]
                GROUP_COHOMOLOGY_POW_CARD) THEN
  UNDISCH_TAC `trivial_group(G:K group)` THEN
  REWRITE_TAC[trivial_group] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[FINITE_SING; CARD_SING; GROUP_POW_1]);;

let GROUP_COHOMOLOGY_RESTRICTION_INFLATION_ZERO = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N n x.
        group_module r G M act /\ N normal_subgroup_of G /\ ~(n = 0) /\
        x IN group_carrier(FST(group_cohomology (quotient_group G N)
               (module_on M (group_invariants (subgroup_generated G N) M act))
               (group_quotient_action act) n))
        ==> group_cohomology_restriction G N M act n
              (group_cohomology_inflation G N M act n x) =
            group_id(FST(group_cohomology (subgroup_generated G N) M act n))`,
  PURE_REWRITE_TAC[module_on] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:K->bool`] GROUP_MODULE_QUOTIENT_GROUP) THEN
  ASM_REWRITE_TAC[module_on] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `group_invariants (subgroup_generated (G:K group) N)
                      (M:B group#(A->B->B)) (act:K->B->B)`]
   SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_INVARIANTS THEN
    MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  ABBREV_TAC
   `MN = (subgroup_generated (FST(M:B group#(A->B->B)))
            (group_invariants (subgroup_generated G (N:K->bool)) M
               (act:K->B->B)),SND M)` THEN
  SUBGOAL_THEN
   `group_carrier(FST(MN:B group#(A->B->B))) =
    group_invariants (subgroup_generated G (N:K->bool)) (M:B group#(A->B->B))
      (act:K->B->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "MN" THEN ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r (MN:B group#(A->B->B),M:B group#(A->B->B))
      (\x:B. x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "MN" THEN
    MATCH_MP_TAC(PURE_REWRITE_RULE[module_on]
      MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN group_carrier(FST(MN:B group#(A->B->B)))
          ==> group_quotient_action (act:K->B->B)
                (group_id(quotient_group G (N:K->bool))) y = y /\
              !g. g IN N ==> act g y = y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `N:K->bool`; `group_id G:K`; `y:B`]
                  GROUP_QUOTIENT_ACTION) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
      check (fun th -> rand(concl th) = `act:K->B->B`)) THEN
    ASM_SIMP_TAC[GROUP_ID; RIGHT_COSET_ID; QUOTIENT_GROUP] THEN
    DISCH_THEN(K ALL_TAC) THEN
    UNDISCH_TAC `(y:B) IN group_invariants (subgroup_generated G (N:K->bool))
                   (M:B group#(A->B->B)) (act:K->B->B)` THEN
    ASM_SIMP_TAC[group_invariants; IN_ELIM_THM;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[group_cohomology_restriction; group_cohomology_inflation] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group G (N:K->bool)`; `MN:B group#(A->B->B)`;
    `group_quotient_action (act:K->B->B)`; `G:K group`;
    `M:B group#(A->B->B)`; `act:K->B->B`;
    `subgroup_generated G (N:K->bool)`; `M:B group#(A->B->B)`;
    `act:K->B->B`; `right_coset G (N:K->bool)`; `\x:B. x`; `\x:K. x`;
    `\x:B. x`; `n:num`; `x:((num->K->bool)->B)->bool`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                 GROUP_HOMOMORPHISM_RIGHT_COSET;
                 GROUP_HOMOMORPHISM_INCLUSION; MODULE_HOMOMORPHISM_ID] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_QUOTIENT_ACTION THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `M:B group#(A->B->B)`] THEN
    ASM_SMT_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated G (N:K->bool)`;
    `quotient_group G (N:K->bool)`; `MN:B group#(A->B->B)`;
    `group_quotient_action (act:K->B->B)`; `M:B group#(A->B->B)`;
    `act:K->B->B`; `\y:K. group_id(quotient_group G (N:K->bool))`;
    `right_coset G (N:K->bool) o (\x:K. x)`; `\x:B. x`;
    `(\x:B. x) o (\x:B. x)`; `n:num`; `x:((num->K->bool)->B)->bool`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; GROUP_HOMOMORPHISM_TRIVIAL;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP; o_THM] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN
    SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ABBREV_TAC `T0 = subgroup_generated (quotient_group G (N:K->bool))
                     {group_id(quotient_group G N)}` THEN
  SUBGOAL_THEN
   `trivial_group(T0:(K->bool)group) /\
    group_id T0 = group_id(quotient_group G (N:K->bool)) /\
    group_module r T0 (MN:B group#(A->B->B)) (group_quotient_action act)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "T0" THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; CONJUNCT2 SUBGROUP_GENERATED;
                 trivial_group; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 TRIVIAL_SUBGROUP_OF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group G (N:K->bool)`; `MN:B group#(A->B->B)`;
    `group_quotient_action (act:K->B->B)`; `T0:(K->bool)group`;
    `MN:B group#(A->B->B)`; `group_quotient_action (act:K->B->B)`;
    `subgroup_generated G (N:K->bool)`; `M:B group#(A->B->B)`;
    `act:K->B->B`; `\x:K->bool. x`; `\x:B. x`;
    `\y:K. group_id(quotient_group G (N:K->bool))`; `\x:B. x`; `n:num`;
    `x:((num->K->bool)->B)->bool`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  REWRITE_TAC[o_DEF] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; MODULE_HOMOMORPHISM_ID;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "T0" THEN REWRITE_TAC[GROUP_HOMOMORPHISM_INCLUSION];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `group_id (T0:(K->bool)group) =
                    group_id(quotient_group G (N:K->bool))`)) THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM_TRIVIAL]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `T0:(K->bool)group`; `quotient_group G (N:K->bool)`;
    `MN:B group#(A->B->B)`; `group_quotient_action (act:K->B->B)`;
    `MN:B group#(A->B->B)`; `group_quotient_action (act:K->B->B)`;
    `\x:K->bool. x`; `\x:B. x`; `n:num`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
    EXPAND_TAC "T0" THEN REWRITE_TAC[GROUP_HOMOMORPHISM_INCLUSION];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  DISCH_THEN(MP_TAC o
             MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((num->K->bool)->B)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `T0:(K->bool)group`; `MN:B group#(A->B->B)`;
                 `group_quotient_action (act:K->B->B)`; `n:num`]
                TRIVIAL_GROUP_COHOMOLOGY_TRIVIAL_GROUP) THEN
  ASM_REWRITE_TAC[trivial_group] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; IN_SING]) THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated G (N:K->bool)`; `T0:(K->bool)group`;
    `MN:B group#(A->B->B)`; `group_quotient_action (act:K->B->B)`;
    `M:B group#(A->B->B)`; `act:K->B->B`;
    `\y:K. group_id(quotient_group G (N:K->bool))`; `\x:B. x`; `n:num`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `group_id (T0:(K->bool)group) =
                  group_id(quotient_group G (N:K->bool))`)) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM_TRIVIAL];
    DISCH_THEN(MP_TAC o
               MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      CONJUNCT1) THEN
    SIMP_TAC[group_homomorphism]]);;

(* ------------------------------------------------------------------------- *)
(* Acyclicity of co-induced modules. Let Coind M be the module of all the    *)
(* functions f from G to M with (g f)(x) = f(x g), the module                *)
(* group_coinduced G {group_id G} M (\g x. x) co-induced from the trivial    *)
(* subgroup. The map (s c)(t)(x) = c(x,t)(1) (group_coinduced_homotopy)      *)
(* is a contracting homotopy, d s + s d = 1 on the cochains of positive      *)
(* degree, so that H^n(G,Coind M) is trivial for all n >= 1. The same holds  *)
(* for the restriction of Coind M to a subgroup and for the invariants of    *)
(* Coind M under a normal subgroup N as a module for G/N, since each of      *)
(* these is isomorphic to a module co-induced from a trivial subgroup.       *)
(* ------------------------------------------------------------------------- *)

let group_coinduced_homotopy = new_definition
 `group_coinduced_homotopy (G:K group) n (c:(num->K)->K->B) =
        RESTRICTION (group_tuples G n)
         (\t. RESTRICTION (group_carrier G)
                (\x. c (group_tuple_cons x t) (group_id G)))`;;

let GROUP_COINDUCED_HOMOTOPY_IN_GROUP_COCHAINS = prove
 (`!G (M:B group#(A->B->B)) n c.
        c IN group_carrier(FST(group_cochains G
               (group_coinduced G {group_id G} M (\g:K x:B. x)) (SUC n)))
        ==> group_coinduced_homotopy G n c IN
            group_carrier(FST(group_cochains G
               (group_coinduced G {group_id G} M (\g:K x:B. x)) n))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GROUP_COINDUCED_TRIVIAL_SUBGROUP_EQ_PRODUCT_MODULE;
              IN_GROUP_COCHAINS] THEN
  STRIP_TAC THEN REWRITE_TAC[group_coinduced_homotopy] THEN
  MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PRODUCT_MODULE]) THEN
  REWRITE_TAC[PRODUCT_MODULE] THEN CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `group_tuple_cons (x:K) t` o
      check (fun th -> try fst(dest_var(fst(dest_forall(concl th)))) = "t"
                       with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[GROUP_TUPLE_CONS; IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[GROUP_ID];
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    AP_THM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[group_tuple_cons] THEN X_GEN_TAC `i:num` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let GROUP_COINDUCED_HOMOTOPY = prove
 (`!G (M:B group#(A->B->B)) n c.
        abelian_group(FST M) /\
        c IN group_carrier(FST(group_cochains G
               (group_coinduced G {group_id G} M (\g:K x:B. x)) (SUC n)))
        ==> group_mul (FST(group_cochains G
               (group_coinduced G {group_id G} M (\g:K x:B. x)) (SUC n)))
             (group_coboundary G (group_coinduced G {group_id G} M (\g x. x))
               (group_coinduced_action G) n
               (group_coinduced_homotopy G n c))
             (group_coinduced_homotopy G (SUC n)
               (group_coboundary G
                 (group_coinduced G {group_id G} M (\g x. x))
                 (group_coinduced_action G) (SUC n) c)) =
            c`,
  let modules = prove
   (`!r G (M:B group#(A->B->B)) n c.
          module r M /\
          c IN group_carrier(FST(group_cochains G
                 (group_coinduced G {group_id G} M (\g:K x:B. x)) (SUC n)))
          ==> group_mul (FST(group_cochains G
                 (group_coinduced G {group_id G} M (\g:K x:B. x)) (SUC n)))
               (group_coboundary G (group_coinduced G {group_id G} M (\g x. x))
                 (group_coinduced_action G) n
                 (group_coinduced_homotopy G n c))
               (group_coinduced_homotopy G (SUC n)
                 (group_coboundary G
                   (group_coinduced G {group_id G} M (\g x. x))
                   (group_coinduced_action G) (SUC n) c)) =
              c`,
    let lemma = prove
     (`!G a s c:A.
            abelian_group G /\ a IN group_carrier G /\ s IN group_carrier G /\
            c IN group_carrier G
            ==> group_mul G (group_mul G a s)
                 (group_mul G c
                   (group_mul G (group_inv G a) (group_inv G s))) =
                c`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `group_mul G c (group_mul G (group_inv G a) (group_inv G s)) =
        group_mul G (group_mul G (group_inv G a) (group_inv G s)) (c:A)`
      SUBST1_TAC THENL
       [ASM_MESON_TAC[abelian_group; GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul G (group_mul G a s)
         (group_mul G (group_inv G a) (group_inv G s)) = group_id G:A`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`G:A group`; `a:A`; `s:A`; `group_inv G (a:A)`;
                       `group_inv G (s:A)`] ABELIAN_GROUP_MUL_MUL_SWAP) THEN
        ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID; GROUP_ID];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `group_mul G a (s:A)`;
                     `group_mul G (group_inv G a) (group_inv G (s:A))`; `c:A`]
                    GROUP_MUL_ASSOC) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_LID]) in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_module r (subgroup_generated G {group_id G})
                     (M:B group#(A->B->B)) (\g:K x:B. x)`
    ASSUME_TAC THENL [MATCH_MP_TAC GROUP_MODULE_TRIVIAL THEN ASM_REWRITE_TAC[];
                      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `\g:K x:B. x`; `{group_id G:K}`]
          GROUP_MODULE_COINDUCED) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `\g:K x:B. x`; `{group_id G:K}`] GROUP_COINDUCED) THEN
    ASM_REWRITE_TAC[TRIVIAL_SUBGROUP_OF] THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `abelian_group(FST(M:B group#(A->B->B))) /\
      abelian_group
       (FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                            (\g:K x:B. x))) /\
      (!x. x IN group_carrier G
           ==> group_homomorphism
                (FST(group_coinduced G {group_id G} M (\g:K x:B. x)),FST M)
                (\f. f x))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP];
        ASM_SMT_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP];
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC GROUP_HOMOMORPHISM_COINDUCED_EVAL THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_coboundary G
       (group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))
       (group_coinduced_action G) (SUC n) c IN
      group_carrier(FST(group_cochains G
       (group_coinduced G {group_id G} M (\g:K x:B. x)) (SUC(SUC n))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_COBOUNDARY_IN_GROUP_COCHAINS THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_coinduced_homotopy G n (c:(num->K)->K->B) IN
      group_carrier(FST(group_cochains G
       (group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))
       n)) /\
      group_coinduced_homotopy G (SUC n)
       (group_coboundary G
         (group_coinduced G {group_id G} M (\g:K x:B. x))
         (group_coinduced_action G) (SUC n) c) IN
      group_carrier(FST(group_cochains G
       (group_coinduced G {group_id G} M (\g:K x:B. x)) (SUC n)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC GROUP_COINDUCED_HOMOTOPY_IN_GROUP_COCHAINS THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`G:K group`;
      `group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)`;
      `SUC n`] GROUP_COCHAINS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[el 3 (CONJUNCTS th)]) THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      concl th = `(c:(num->K)->K->B) IN group_carrier(FST(group_cochains G
        (group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))
        (SUC n)))`)) THEN
    REWRITE_TAC[IN_GROUP_COCHAINS] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM(REWRITE_RULE[GSYM RESTRICTION_FIXPOINT]
      (ASSUME `(c:(num->K)->K->B) IN
               EXTENSIONAL (group_tuples G (SUC n))`))] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(c:(num->K)->K->B) t IN
      group_carrier(FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                                        (\g:K x:B. x)))`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    REWRITE_TAC[MESON[IN] `!s f:A->B. EXTENSIONAL s f <=> f IN EXTENSIONAL s`]
    THEN STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM(REWRITE_RULE[GSYM RESTRICTION_FIXPOINT]
      (ASSUME `(c:(num->K)->K->B) t IN EXTENSIONAL (group_carrier G)`))] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_TUPLES_SUC] o
      check (fun th -> concl th = `(t:num->K) IN group_tuples G (SUC n)`)) THEN
    SUBGOAL_THEN
     `!s. s IN group_tuples G (SUC n)
          ==> (c:(num->K)->K->B) s IN
              group_carrier(FST(group_coinduced G {group_id G}
                                  (M:B group#(A->B->B)) (\g:K x:B. x))) /\
              (!y. y IN group_carrier G ==> c s y IN group_carrier(FST M))`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!s. s IN group_tuples G n
           ==> group_coinduced_homotopy G n (c:(num->K)->K->B) s IN
               group_carrier(FST(group_coinduced G {group_id G}
                                   (M:B group#(A->B->B)) (\g:K x:B. x)))) /\
      (!s y. s IN group_tuples G n /\ y IN group_carrier G
             ==> group_coinduced_homotopy G n c s y =
                 c (group_tuple_cons y s) (group_id G))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
         `group_coinduced_homotopy G n (c:(num->K)->K->B) IN
          group_carrier(FST(group_cochains G
           (group_coinduced G {group_id G} (M:B group#(A->B->B))
                            (\g:K x:B. x)) n))`)) THEN
        REWRITE_TAC[IN_GROUP_COCHAINS] THEN SIMP_TAC[];
        SIMP_TAC[group_coinduced_homotopy; RESTRICTION]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_coboundary G
       (group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))
       (group_coinduced_action G) n (group_coinduced_homotopy G n c) t x =
      group_mul (FST M)
       ((c:(num->K)->K->B) (group_tuple_cons (group_mul G x (t 0)) (t o SUC))
          (group_id G))
       (group_sum (FST M) (0..n)
         (\k. if EVEN k
              then group_inv (FST M)
                    (c (group_tuple_cons x (group_tuple_merge G k t))
                       (group_id G))
              else c (group_tuple_cons x (group_tuple_merge G k t))
                     (group_id G)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`G:K group`;
        `group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)`;
        `group_coinduced_action (G:K group):K->(K->B)->K->B`; `n:num`;
        `group_coinduced_homotopy G n (c:(num->K)->K->B)`; `t:num->K`]
       GROUP_COBOUNDARY_APPLY) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
        try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_mul"
        with Failure _ -> false)) THEN
      REWRITE_TAC[RESTRICTION; ASSUME `(x:K) IN group_carrier G`] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                             (\g:K x:B. x))`;
        `FST(M:B group#(A->B->B))`; `n:num`; `\f:K->B. f x`;
        `\k. group_coinduced_homotopy G n (c:(num->K)->K->B)
                (group_tuple_merge G k t)`]
       ABELIAN_GROUP_SUM_SIGNED_HOMOMORPHIC_IMAGE)) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
          MATCH_MP_TAC GROUP_TUPLE_MERGE_IN_GROUP_TUPLES THEN
          FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[group_coinduced_action; RESTRICTION;
                  ASSUME `(x:K) IN group_carrier G`] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_TUPLE_MERGE_IN_GROUP_TUPLES];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_coinduced_homotopy G (SUC n)
       (group_coboundary G
         (group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))
         (group_coinduced_action G) (SUC n) c) t x =
      group_mul (FST M) ((c:(num->K)->K->B) t x)
       (group_mul (FST M)
         (group_inv (FST M)
           (c (group_tuple_cons (group_mul G x (t 0)) (t o SUC)) (group_id G)))
         (group_sum (FST M) (0..n)
           (\k. if ~EVEN k
                then group_inv (FST M)
                      (c (group_tuple_cons x (group_tuple_merge G k t))
                         (group_id G))
                else c (group_tuple_cons x (group_tuple_merge G k t))
                       (group_id G))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_coinduced_homotopy; RESTRICTION;
                  ASSUME `(t:num->K) IN group_tuples G (SUC n)`;
                  ASSUME `(x:K) IN group_carrier G`] THEN
      MP_TAC(ISPECL
       [`G:K group`;
        `group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)`;
        `group_coinduced_action (G:K group):K->(K->B)->K->B`; `SUC n`;
        `c:(num->K)->K->B`; `group_tuple_cons (x:K) t`]
       GROUP_COBOUNDARY_APPLY) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[GROUP_TUPLE_CONS]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[GROUP_TUPLE_CONS] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
        try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_mul"
        with Failure _ -> false)) THEN
      REWRITE_TAC[RESTRICTION; GROUP_ID] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`FST(group_coinduced G {group_id G} (M:B group#(A->B->B))
                             (\g:K x:B. x))`;
        `FST(M:B group#(A->B->B))`; `SUC n`; `\f:K->B. f (group_id G)`;
        `\k. (c:(num->K)->K->B)
               (group_tuple_merge G k (group_tuple_cons x t))`]
       ABELIAN_GROUP_SUM_SIGNED_HOMOMORPHIC_IMAGE)) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[GROUP_ID];
          REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
          MATCH_MP_TAC GROUP_TUPLE_MERGE_IN_GROUP_TUPLES THEN
          ASM_REWRITE_TAC[GROUP_TUPLE_CONS]];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[group_coinduced_action; RESTRICTION; GROUP_ID] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID] THEN AP_TERM_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_NUMSEG_SUC_LEFT o
        lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[EVEN] THEN
        MATCH_MP_TAC GROUP_INV THEN
        SUBGOAL_THEN
         `group_tuple_merge G 0 (group_tuple_cons (x:K) t) IN
          group_tuples G (SUC n)`
        MP_TAC THENL
         [MATCH_MP_TAC GROUP_TUPLE_MERGE_IN_GROUP_TUPLES THEN
          ASM_REWRITE_TAC[GROUP_TUPLE_CONS];
          ASM_SIMP_TAC[GROUP_ID]];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF; GROUP_TUPLE_MERGE_TUPLE_CONS; EVEN];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`FST(M:B group#(A->B->B))`; `1`; `n:num`;
      `\k. (c:(num->K)->K->B)
             (group_tuple_cons x (group_tuple_merge G k t)) (group_id G)`]
     ABELIAN_GROUP_SUM_SIGNED_OFFSET) THEN
    REWRITE_TAC[EVEN_ADD; ARITH] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `group_tuple_cons (x:K) (group_tuple_merge G k t) IN
        group_tuples G (SUC n)`
      MP_TAC THENL
       [ASM_SIMP_TAC[GROUP_TUPLE_CONS; GROUP_TUPLE_MERGE_IN_GROUP_TUPLES];
        ASM_SIMP_TAC[GROUP_ID]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC lemma THEN
    ASM_REWRITE_TAC[GROUP_SUM] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `group_tuple_cons (group_mul G x ((t:num->K) 0)) (t o SUC) IN
        group_tuples G (SUC n)`
      MP_TAC THENL
       [ASM_SIMP_TAC[GROUP_TUPLE_CONS; GROUP_MUL];
        ASM_SIMP_TAC[GROUP_ID]];
      ASM_SIMP_TAC[]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `G:K group`; `zmodule(FST(M:B group#(A->B->B)))`;
    `n:num`; `c:(num->K)->K->B`] modules) THEN
  ASM_REWRITE_TAC[MODULE_ZMODULE] THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[GROUP_COINDUCED_TRIVIAL_SUBGROUP_EQ_PRODUCT_MODULE;
              group_cochains; group_coboundary; module_on;
              product_module; zmodule; FST] THEN
  SIMP_TAC[]);;

let TRIVIAL_GROUP_COHOMOLOGY_COINDUCED = prove
 (`!G (M:B group#(A->B->B)) n.
        abelian_group(FST M) /\ ~(n = 0)
        ==> trivial_group
             (FST(group_cohomology G
                   (group_coinduced G {group_id G} M (\g:K x:B. x))
                   (group_coinduced_action G) n))`,
  let modules = prove
   (`!r G (M:B group#(A->B->B)) n.
          module r M /\ ~(n = 0)
          ==> trivial_group
               (FST(group_cohomology G
                     (group_coinduced G {group_id G} M (\g:K x:B. x))
                     (group_coinduced_action G) n))`,
    REPEAT GEN_TAC THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `m:num` SUBST1_TAC)
     (SPEC `n:num` num_CASES) THEN
    REWRITE_TAC[NOT_SUC] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN) THEN
    SUBGOAL_THEN
     `group_module r (subgroup_generated G {group_id G})
                     (M:B group#(A->B->B)) (\g:K x:B. x)`
    ASSUME_TAC THENL [MATCH_MP_TAC GROUP_MODULE_TRIVIAL THEN ASM_REWRITE_TAC[];
                      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `\g:K x:B. x`; `{group_id G:K}`]
          GROUP_MODULE_COINDUCED) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `\g:K x:B. x`; `{group_id G:K}`] GROUP_COINDUCED) THEN
    ASM_REWRITE_TAC[TRIVIAL_SUBGROUP_OF] THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!c. c IN group_cocycles G
                 (group_coinduced G {group_id G} (M:B group#(A->B->B))
                                  (\g:K x:B. x))
                 (group_coinduced_action G) (SUC m)
          ==> c IN group_coboundaries G
                    (group_coinduced G {group_id G} M (\g:K x:B. x))
                    (group_coinduced_action G) (SUC m)`
    ASSUME_TAC THENL
     [X_GEN_TAC `c:(num->K)->K->B` THEN
      REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `m:num`;
                     `c:(num->K)->K->B`] GROUP_COINDUCED_HOMOTOPY) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `group_coinduced_homotopy G (SUC m)
         (group_id(FST(group_cochains G
           (group_coinduced G {group_id G} (M:B group#(A->B->B))
                            (\g:K x:B. x)) (SUC(SUC m))))) =
        group_id(FST(group_cochains G
          (group_coinduced G {group_id G} M (\g:K x:B. x)) (SUC m)))`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL
         [`G:K group`;
          `group_coinduced G {group_id G} (M:B group#(A->B->B))
                           (\g:K x:B. x)`; `SUC(SUC m)`] GROUP_COCHAINS) THEN
        MP_TAC(ISPECL
         [`G:K group`;
          `group_coinduced G {group_id G} (M:B group#(A->B->B))
                           (\g:K x:B. x)`; `SUC m`] GROUP_COCHAINS) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[el 1 (CONJUNCTS th)]) THEN
        DISCH_THEN(fun th -> REWRITE_TAC[el 1 (CONJUNCTS th)]) THEN
        REWRITE_TAC[group_coinduced_homotopy; RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
        X_GEN_TAC `x:K` THEN
        DISCH_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION; GROUP_TUPLE_CONS; GROUP_ID];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_coboundary G
         (group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))
         (group_coinduced_action G) m
         (group_coinduced_homotopy G m (c:(num->K)->K->B)) IN
        group_carrier(FST(group_cochains G
         (group_coinduced G {group_id G} M (\g:K x:B. x)) (SUC m)))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC GROUP_COBOUNDARY_IN_GROUP_COCHAINS THEN
        EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC GROUP_COINDUCED_HOMOTOPY_IN_GROUP_COCHAINS THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[group_coboundaries; group_image] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN
      MATCH_MP_TAC GROUP_COINDUCED_HOMOTOPY_IN_GROUP_COCHAINS THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `SUC m` o
      MATCH_MP GROUP_COHOMOLOGY_CLASS_CLAUSES o
      check (fun th -> rand(concl th) = `group_coinduced_action (G:K group)
                                          :K->(K->B)->K->B`)) THEN
    FIRST_ASSUM(MP_TAC o SPEC `SUC m` o
      MATCH_MP SUBMODULE_GROUP_COBOUNDARIES_COCYCLES o
      check (fun th -> rand(concl th) = `group_coinduced_action (G:K group)
                                          :K->(K->B)->K->B`)) THEN
    FIRST_ASSUM(MP_TAC o SPEC `SUC m` o MATCH_MP SUBGROUP_GROUP_COCYCLES o
      check (fun th -> rand(concl th) = `group_coinduced_action (G:K group)
                                          :K->(K->B)->K->B`)) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[trivial_group;
      MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
      check (fun th -> rand(concl th) = `group_coinduced_action (G:K group)
                                          :K->(K->B)->K->B`)) THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `X:((num->K)->K->B)->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `c:(num->K)->K->B`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN
      EXISTS_TAC
       `group_id(FST(group_cochains G
          (group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))
          (SUC m)))` THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]]]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `G:K group`; `zmodule(FST(M:B group#(A->B->B)))`;
    `n:num`] modules) THEN
  ASM_REWRITE_TAC[MODULE_ZMODULE] THEN
  SUBGOAL_THEN
   `group_coinduced G {group_id G} (zmodule(FST(M:B group#(A->B->B))))
                    (\g:K x:B. x) =
    (FST(group_coinduced G {group_id G} M (\g:K x:B. x)),
     SND(group_coinduced G {group_id G} (zmodule(FST M)) (\g:K x:B. x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_coinduced; module_on; product_module; zmodule;
                FST; SND];
    REWRITE_TAC[GROUP_COHOMOLOGY_ANY_SCALARS]]);;

let TRIVIAL_GROUP_COHOMOLOGY_COINDUCED_SUBGROUP = prove
 (`!G (M:B group#(A->B->B)) N n.
        abelian_group(FST M) /\ N subgroup_of G /\ ~(n = 0)
        ==> trivial_group
             (FST(group_cohomology (subgroup_generated G N)
                   (group_coinduced G {group_id G} M (\g:K x:B. x))
                   (group_coinduced_action G) n))`,
  let modules = prove
   (`!r G (M:B group#(A->B->B)) N n.
          module r M /\ N subgroup_of G /\ ~(n = 0)
          ==> trivial_group
               (FST(group_cohomology (subgroup_generated G N)
                     (group_coinduced G {group_id G} M (\g:K x:B. x))
                     (group_coinduced_action G) n))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ABBREV_TAC
     `tv = IMAGE (\x:K. @y. y IN left_coset G x (N:K->bool))
                (group_carrier G)` THEN
    SUBGOAL_THEN
     `!x:K. x IN group_carrier G
            ==> (@y. y IN left_coset G x N) IN tv /\
                (@y. y IN left_coset G x N) IN group_carrier G /\
                group_mul G (group_inv G (@y. y IN left_coset G x N)) x IN N /\
                group_mul G (@y. y IN left_coset G x N)
                  (group_mul G (group_inv G (@y. y IN left_coset G x N)) x) =
                x`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:K group`; `N:K->bool`; `x:K`]
        LEFT_COSET_REPRESENTATIVE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REPEAT CONJ_TAC THENL
       [EXPAND_TAC "tv" THEN REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:K` THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`G:K group`; `N:K->bool`; `x:K`;
                       `@y:K. y IN left_coset G x N`] LEFT_COSET_EQ) THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`G:K group`; `N:K->bool`;
                       `@y:K. y IN left_coset G x N`; `x:K`]
          LEFT_COSET_EQ) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t n:K. t IN tv /\ n IN N
              ==> t IN group_carrier G /\
                  (@y. y IN left_coset G (group_mul G t n) N) = t /\
                  group_mul G t n IN group_carrier G /\
                  group_mul G (group_inv G t) (group_mul G t n) = n`
    ASSUME_TAC THENL
     [EXPAND_TAC "tv" THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:K` THEN DISCH_TAC THEN X_GEN_TAC `m:K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:K group`; `N:K->bool`; `x:K`]
        LEFT_COSET_REPRESENTATIVE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(m:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_LID] THEN
      SUBGOAL_THEN
         `left_coset G (group_mul G (@y. y IN left_coset G x N) (m:K)) N =
          left_coset G x N`
        (fun th -> REWRITE_TAC[th]) THEN
        TRANS_TAC EQ_TRANS
          `left_coset G (@y. y IN left_coset G x N) (N:K->bool)` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`G:K group`; `N:K->bool`;
          `group_mul G (@y:K. y IN left_coset G x N) m`;
          `@y:K. y IN left_coset G x N`] LEFT_COSET_EQ) THEN
        ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC;
                     GROUP_MUL_LINV; GROUP_MUL_RID] THEN
        MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(subgroup_generated G (N:K->bool)) = N /\
      group_mul (subgroup_generated G N) = group_mul G /\
      group_id (subgroup_generated G N) = group_id G`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   CONJUNCT2 SUBGROUP_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module r (product_module tv (\t:K. (M:B group#(A->B->B))))`
    ASSUME_TAC THENL
     [REWRITE_TAC[MODULE_PRODUCT_MODULE] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subgroup_generated G (N:K->bool)`;
                   `product_module tv (\t:K. (M:B group#(A->B->B)))`; `n:num`]
                  TRIVIAL_GROUP_COHOMOLOGY_COINDUCED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN);
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(q <=> p) ==> p ==> q`) THEN
    MATCH_MP_TAC ISOMORPHIC_GROUP_TRIVIALITY THEN
    MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_ISOMORPHIC THEN
    EXISTS_TAC
     `group_cohomology_map (subgroup_generated G (N:K->bool))
       (group_coinduced (subgroup_generated G N) {group_id G}
          (product_module tv (\t:K. (M:B group#(A->B->B)))) (\g:K x:K->B. x))
       (group_coinduced_action (subgroup_generated G N)) n
       (\f:K->B. RESTRICTION N
          (\m:K. RESTRICTION tv (\t:K. f(group_mul G t m))))` THEN
    SUBGOAL_THEN
     `group_module r (subgroup_generated G {group_id G})
                     (M:B group#(A->B->B)) (\g:K x:B. x) /\
      group_module r (subgroup_generated (subgroup_generated G (N:K->bool))
                                        {group_id G})
                     (product_module tv (\t:K. (M:B group#(A->B->B))))
                     (\g:K x:K->B. x)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC GROUP_MODULE_TRIVIAL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `{group_id G} subgroup_of subgroup_generated G (N:K->bool)`
    ASSUME_TAC THENL
     [SUBST1_TAC(SYM(ASSUME
        `group_id (subgroup_generated G (N:K->bool)) = group_id G`)) THEN
      REWRITE_TAC[TRIVIAL_SUBGROUP_OF];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `\g:K x:B. x`; `{group_id G:K}`]
          GROUP_MODULE_COINDUCED) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `\g:K x:B. x`; `{group_id G:K}`] GROUP_COINDUCED) THEN
    ASM_REWRITE_TAC[TRIVIAL_SUBGROUP_OF] THEN STRIP_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (N:K->bool)`;
                   `product_module tv (\t:K. (M:B group#(A->B->B)))`;
                   `\g:K x:K->B. x`; `{group_id G:K}`]
                     GROUP_MODULE_COINDUCED) THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (N:K->bool)`;
                   `product_module tv (\t:K. (M:B group#(A->B->B)))`;
                   `\g:K x:K->B. x`; `{group_id G:K}`] GROUP_COINDUCED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_module r (subgroup_generated G (N:K->bool))
        (group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))
        (group_coinduced_action G)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(FST(product_module tv (\t:K. (M:B group#(A->B->B))))) =
      cartesian_product tv (\t. group_carrier(FST M)) /\
      group_mul (FST(product_module tv (\t:K. (M:B group#(A->B->B))))) =
      (\x y. RESTRICTION tv (\i. group_mul (FST M) (x i) (y i))) /\
      SND(product_module tv (\t:K. (M:B group#(A->B->B)))) =
      (\a x. RESTRICTION tv (\i. SND M a (x i)))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[product_module; PRODUCT_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_module_homomorphism r (subgroup_generated G (N:K->bool))
       (group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x),
        group_coinduced (subgroup_generated G N) {group_id G}
          (product_module tv (\t:K. M)) (\g:K x:K->B. x))
       (group_coinduced_action G,
        group_coinduced_action (subgroup_generated G N))
       (\f:K->B. RESTRICTION N
          (\m:K. RESTRICTION tv (\t:K. f(group_mul G t m))))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[group_module_homomorphism; module_homomorphism;
                      GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                      IN_ELIM_THM; IN_SING; RESTRICTION_IN_CARTESIAN_PRODUCT;
                      group_coinduced_action] THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `f:K->B` THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
        STRIP_TAC THEN CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
          REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `(x:K) IN group_carrier G` ASSUME_TAC THENL
           [ASM SET_TAC[]; ASM_SIMP_TAC[GROUP_MUL_LID]]];
        MAP_EVERY X_GEN_TAC [`f:K->B`; `h:K->B`] THEN
        REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
        REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `m:K` THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION; RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `t:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
        MAP_EVERY X_GEN_TAC [`a:A`; `f:K->B`] THEN
        REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
        REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `m:K` THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION; RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `t:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
        MAP_EVERY X_GEN_TAC [`g:K`; `f:K->B`] THEN
        REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
        REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `m:K` THEN
        DISCH_TAC THEN
        SUBGOAL_THEN `group_mul G (m:K) g IN N` ASSUME_TAC THENL
         [ASM_SMT_TAC[IN_SUBGROUP_MUL]; ALL_TAC] THEN
        ASM_REWRITE_TAC[RESTRICTION; RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `t:K` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(m:K) IN group_carrier G /\ (g:K) IN group_carrier G`
        STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w:K->K->B.
        w IN cartesian_product N
              (\x. cartesian_product tv
               (\t. group_carrier(FST(M:B group#(A->B->B)))))
        ==> RESTRICTION (group_carrier G)
              (\x:K. w (group_mul G
                         (group_inv G (@y. y IN left_coset G x N)) x)
                       (@y. y IN left_coset G x N)) IN
            cartesian_product (group_carrier G) (\x. group_carrier(FST M)) /\
            RESTRICTION N (\m:K. RESTRICTION tv (\t:K.
              RESTRICTION (group_carrier G)
               (\x:K. w (group_mul G
                          (group_inv G (@y. y IN left_coset G x N)) x)
                        (@y. y IN left_coset G x N)) (group_mul G t m))) = w`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:K->K->B` THEN DISCH_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
        X_GEN_TAC `x:K` THEN DISCH_TAC THEN
        UNDISCH_TAC
         `(w:K->K->B) IN cartesian_product N
            (\x. cartesian_product tv
             (\t. group_carrier(FST(M:B group#(A->B->B)))))` THEN
        REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
        DISCH_THEN(MP_TAC o SPEC
          `group_mul G (group_inv G (@y. y IN left_coset G x N)) (x:K)` o
          CONJUNCT2) THEN
        ASM_SIMP_TAC[IN_CARTESIAN_PRODUCT];
        REWRITE_TAC[RESTRICTION_UNIQUE] THEN
        UNDISCH_TAC
         `(w:K->K->B) IN cartesian_product N
            (\x. cartesian_product tv
             (\t. group_carrier(FST(M:B group#(A->B->B)))))` THEN
        REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wv")) THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:K` THEN DISCH_TAC THEN
        USE_THEN "wv" (STRIP_ASSUME_TAC o
          C MP (ASSUME `(m:K) IN N`) o SPEC `m:K`) THEN
        ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `t:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f:K->B.
        f IN cartesian_product (group_carrier G)
               (\x. group_carrier(FST(M:B group#(A->B->B))))
        ==> RESTRICTION (group_carrier G)
              (\x:K. RESTRICTION N
                 (\m:K. RESTRICTION tv (\t:K. f(group_mul G t m)))
                 (group_mul G (group_inv G (@y. y IN left_coset G x N)) x)
                 (@y. y IN left_coset G x N)) = f`
    ASSUME_TAC THENL
     [X_GEN_TAC `f:K->B` THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN
      X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `subgroup_generated G (N:K->bool)`;
      `group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)`;
      `group_coinduced_action (G:K group):K->(K->B)->K->B`;
      `group_coinduced (subgroup_generated G (N:K->bool)) {group_id G}
         (product_module tv (\t:K. (M:B group#(A->B->B)))) (\g:K x:K->B. x)`;
      `group_coinduced_action (subgroup_generated G (N:K->bool)):
         K->(K->K->B)->K->K->B`;
      `\f:K->B. RESTRICTION N
          (\m:K. RESTRICTION tv (\t:K. f(group_mul G t m)))`;
      `\w:K->K->B. RESTRICTION (group_carrier G)
          (\x:K. w (group_mul G (group_inv G (@y. y IN left_coset G x N)) x)
                   (@y. y IN left_coset G x N))`;
      `n:num`] MODULE_ISOMORPHISMS_GROUP_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL
     [ALL_TAC;
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISMS_IMP_ISOMORPHISM) THEN
      REWRITE_TAC[MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM]] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_INVERSE THEN
    EXISTS_TAC `\f:K->B. RESTRICTION N
          (\m:K. RESTRICTION tv (\t:K. f(group_mul G t m)))` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN ASM_SIMP_TAC[] THEN
    GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_LID]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `G:K group`; `zmodule(FST(M:B group#(A->B->B)))`;
    `N:K->bool`; `n:num`] modules) THEN
  ASM_REWRITE_TAC[MODULE_ZMODULE] THEN
  SUBGOAL_THEN
   `group_coinduced G {group_id G} (zmodule(FST(M:B group#(A->B->B))))
                    (\g:K x:B. x) =
    (FST(group_coinduced G {group_id G} M (\g:K x:B. x)),
     SND(group_coinduced G {group_id G} (zmodule(FST M)) (\g:K x:B. x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_coinduced; module_on; product_module; zmodule;
                FST; SND];
    REWRITE_TAC[GROUP_COHOMOLOGY_ANY_SCALARS]]);;

let TRIVIAL_GROUP_COHOMOLOGY_COINDUCED_INVARIANTS = prove
 (`!G (M:B group#(A->B->B)) N n.
        abelian_group(FST M) /\ N normal_subgroup_of G /\ ~(n = 0)
        ==> trivial_group
             (FST(group_cohomology (quotient_group G N)
                   (module_on
                     (group_coinduced G {group_id G} M (\g:K x:B. x))
                     (group_invariants (subgroup_generated G N)
                       (group_coinduced G {group_id G} M (\g:K x:B. x))
                       (group_coinduced_action G)))
                   (group_quotient_action (group_coinduced_action G)) n))`,
  let modules = prove
   (`!r G (M:B group#(A->B->B)) N n.
          module r M /\ N normal_subgroup_of G /\ ~(n = 0)
          ==> trivial_group
               (FST(group_cohomology (quotient_group G N)
                     (module_on
                       (group_coinduced G {group_id G} M (\g:K x:B. x))
                       (group_invariants (subgroup_generated G N)
                         (group_coinduced G {group_id G} M (\g:K x:B. x))
                         (group_coinduced_action G)))
                     (group_quotient_action (group_coinduced_action G)) n))`,
    let c3 = `group_carrier(FST(group_coinduced (quotient_group G (N:K->bool))
                {group_id(quotient_group G N)} (M:B group#(A->B->B))
                (\g:K->bool x:B. x)))`
    and cn = `group_carrier(subgroup_generated
                (FST(C1:(K->B)group#(A->(K->B)->K->B)))
                (group_invariants (subgroup_generated G (N:K->bool)) C1
                   (group_coinduced_action G)))` in
    let C3_TAC = FIRST_ASSUM(SUBST1_TAC o check (fun th ->
                   is_eq(concl th) && lhs(concl th) = c3))
    and CN_TAC = FIRST_ASSUM(SUBST1_TAC o check (fun th ->
                   is_eq(concl th) && lhs(concl th) = cn))
    and isl1 th =
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "cartesian_product"
                               with Failure _ -> false)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "group_invariants"
                               with Failure _ -> false)) (concl th) in
    let L1M_TAC = FIRST_ASSUM(MATCH_MP_TAC o check isl1)
    and L1A_TAC = FIRST_ASSUM((fun th -> ACCEPT_TAC(CONJUNCT2(MP
        (SPEC `y:(K->bool)->B` th)
        (ASSUME `(y:(K->bool)->B) IN cartesian_product
                   (group_carrier(quotient_group G (N:K->bool)))
                   (\x. group_carrier(FST(M:B group#(A->B->B))))`)))) o
        check isl1) in
    (PURE_REWRITE_TAC[module_on] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    SUBGOAL_THEN
     `group_module r (subgroup_generated G {group_id G})
                     (M:B group#(A->B->B)) (\g:K x:B. x)`
    ASSUME_TAC THENL [MATCH_MP_TAC GROUP_MODULE_TRIVIAL THEN ASM_REWRITE_TAC[];
                      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `\g:K x:B. x`; `{group_id G:K}`]
          GROUP_MODULE_COINDUCED) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `\g:K x:B. x`; `{group_id G:K}`] GROUP_COINDUCED) THEN
    ASM_REWRITE_TAC[TRIVIAL_SUBGROUP_OF] THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x m:K. x IN group_carrier G /\ m IN N
              ==> right_coset G N (group_mul G x m) = right_coset G N x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(m:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`G:K group`; `N:K->bool`; `group_mul G x (m:K)`; `x:K`]
        RIGHT_COSET_EQ) THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`G:K group`; `N:K->bool`; `group_mul G x (m:K)`; `x:K`]
        IN_RIGHT_COSET) THEN
      ASM_SIMP_TAC[GROUP_MUL; group_div] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `(N:K->bool) normal_subgroup_of G` THEN
      REWRITE_TAC[normal_subgroup_of] THEN
      DISCH_THEN(MP_TAC o SPEC `x:K` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
      MAP_EVERY EXISTS_TAC [`x:K`; `m:K`] THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
    (ABBREV_TAC `C1 = group_coinduced G {group_id G} (M:B group#(A->B->B))
                                     (\g:K x:B. x)`) THEN
    (SUBGOAL_THEN
     `!f:K->B. f IN group_invariants (subgroup_generated G (N:K->bool))
                      (C1:(K->B)group#(A->(K->B)->K->B))
                      (group_coinduced_action G) <=>
               f IN group_carrier(FST C1) /\
               !m. m IN N ==> group_coinduced_action G m f = f`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[group_invariants; IN_ELIM_THM;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
     `!f x y:K. f IN group_invariants (subgroup_generated G (N:K->bool))
                       (C1:(K->B)group#(A->(K->B)->K->B))
                       (group_coinduced_action G) /\
                x IN group_carrier G /\ y IN right_coset G N x
                ==> (f:K->B) y = f x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                     `C1:(K->B)group#(A->(K->B)->K->B)`;
                     `group_coinduced_action (G:K group):K->(K->B)->K->B`;
                     `N:K->bool`; `x:K`; `y:K`; `f:K->B`]
                    GROUP_INVARIANTS_RIGHT_COSET) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o C AP_THM `group_id G:K`) THEN
      SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
       [UNDISCH_TAC `(y:K) IN right_coset G N x` THEN
        REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
        ASM_SMT_TAC[GROUP_MUL; SUBSET];
        ALL_TAC] THEN
      ASM_SIMP_TAC[group_coinduced_action; RESTRICTION; GROUP_ID;
                   GROUP_MUL_LID];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
     `group_module r (subgroup_generated G (N:K->bool))
        (C1:(K->B)group#(A->(K->B)->K->B)) (group_coinduced_action G)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
     `group_invariants (subgroup_generated G (N:K->bool)) C1
        (group_coinduced_action G) subgroup_of
      FST(C1:(K->B)group#(A->(K->B)->K->B))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (N:K->bool)`;
                     `C1:(K->B)group#(A->(K->B)->K->B)`;
                     `group_coinduced_action (G:K group):K->(K->B)->K->B`]
                    SUBMODULE_GROUP_INVARIANTS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[submodule];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
     `group_carrier(subgroup_generated (FST(C1:(K->B)group#(A->(K->B)->K->B)))
        (group_invariants (subgroup_generated G (N:K->bool)) C1
           (group_coinduced_action G))) =
      group_invariants (subgroup_generated G N) C1
                       (group_coinduced_action G) /\
      group_mul (subgroup_generated (FST C1)
        (group_invariants (subgroup_generated G N) C1
           (group_coinduced_action G))) = group_mul (FST C1)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
      MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
    (MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `C1:(K->B)group#(A->(K->B)->K->B)`;
                   `group_coinduced_action (G:K group):K->(K->B)->K->B`;
                   `N:K->bool`]
       (PURE_REWRITE_RULE[module_on] GROUP_MODULE_QUOTIENT_GROUP)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
    (SUBGOAL_THEN
     `group_module r (subgroup_generated (quotient_group G (N:K->bool))
                       {group_id(quotient_group G N)})
                     (M:B group#(A->B->B)) (\g:K->bool x:B. x)`
    ASSUME_TAC THENL [MATCH_MP_TAC GROUP_MODULE_TRIVIAL THEN ASM_REWRITE_TAC[];
                      ALL_TAC]) THEN
    (MP_TAC(ISPECL [`r:A ring`; `quotient_group G (N:K->bool)`;
                   `M:B group#(A->B->B)`; `\g:K->bool x:B. x`;
                   `{group_id(quotient_group G (N:K->bool))}`]
                  GROUP_MODULE_COINDUCED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[TRIVIAL_SUBGROUP_OF]; DISCH_TAC]) THEN
    (MP_TAC(ISPECL [`r:A ring`; `quotient_group G (N:K->bool)`;
                   `M:B group#(A->B->B)`; `\g:K->bool x:B. x`;
                   `{group_id(quotient_group G (N:K->bool))}`]
                  GROUP_COINDUCED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[TRIVIAL_SUBGROUP_OF]; STRIP_TAC]) THEN
    (SUBGOAL_THEN
     `(!x. x IN group_carrier G
           ==> right_coset G (N:K->bool) x IN
             group_carrier(quotient_group G N)) /\
      (!X. X IN group_carrier(quotient_group G (N:K->bool))
           ==> (@x. x IN X) IN group_carrier G /\
               right_coset G N (@x. x IN X) = X)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC] THEN CONJ_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:K group`; `N:K->bool`; `x:K`]
        RIGHT_COSET_REPRESENTATIVE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:K group`; `N:K->bool`;
                     `@y:K. y IN right_coset G N x`; `x:K`]
        RIGHT_COSET_EQ) THEN
      ASM_REWRITE_TAC[group_div];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`quotient_group G (N:K->bool)`;
                   `M:B group#(A->B->B)`; `n:num`]
                  TRIVIAL_GROUP_COHOMOLOGY_COINDUCED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN);
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(q <=> p) ==> p ==> q`) THEN
    MATCH_MP_TAC ISOMORPHIC_GROUP_TRIVIALITY THEN
    MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_ISOMORPHIC THEN
    EXISTS_TAC
     `group_cohomology_map (quotient_group G (N:K->bool))
       (group_coinduced (quotient_group G N) {group_id(quotient_group G N)}
          (M:B group#(A->B->B)) (\g:K->bool x:B. x))
       (group_coinduced_action (quotient_group G N)) n
       (\f:K->B. RESTRICTION (group_carrier(quotient_group G N))
          (\X:K->bool. f(@x. x IN X)))`) THEN
    (SUBGOAL_THEN
     `group_module_homomorphism r (quotient_group G (N:K->bool))
       ((subgroup_generated (FST(C1:(K->B)group#(A->(K->B)->K->B)))
          (group_invariants (subgroup_generated G N) C1
             (group_coinduced_action G)),SND C1),
        group_coinduced (quotient_group G N) {group_id(quotient_group G N)}
          (M:B group#(A->B->B)) (\g:K->bool x:B. x))
       (group_quotient_action (group_coinduced_action G),
        group_coinduced_action (quotient_group G N))
       (\f:K->B. RESTRICTION (group_carrier(quotient_group G N))
          (\X:K->bool. f(@x. x IN X)))`
    ASSUME_TAC THENL
   [(REWRITE_TAC[group_module_homomorphism; module_homomorphism;
                  GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; FST; SND] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC) THENL
     [(X_GEN_TAC `f:K->B` THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
        DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
        CONJ_TAC) THENL
       [(REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
            X_GEN_TAC `X:K->bool` THEN DISCH_TAC) THEN
            (FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
        `!i:K. i IN group_carrier G ==> (f:K->B) i IN group_carrier
         (FST(M:B group#(A->B->B)))`)) THEN
          ASM_SIMP_TAC[]);
        MAP_EVERY X_GEN_TAC [`Y:K->bool`; `X:K->bool`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
        MP_TAC(ISPECL [`quotient_group G (N:K->bool)`; `X:K->bool`]
          GROUP_MUL_LID) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC];
      (MAP_EVERY X_GEN_TAC [`f:K->B`; `h:K->B`] THEN
        REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
        DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
        REWRITE_TAC[RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `X:K->bool` THEN DISCH_TAC) THEN
        (SUBGOAL_THEN `(@x:K. x IN X) IN group_carrier G` ASSUME_TAC THENL
        [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[RESTRICTION]);
      MAP_EVERY X_GEN_TAC [`a:A`; `f:K->B`] THEN
        REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
        DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
        REWRITE_TAC[RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(@x:K. x IN X) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION];
      (MAP_EVERY X_GEN_TAC [`Y:K->bool`; `f:K->B`] THEN
        REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
        DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
        REWRITE_TAC[group_quotient_action; group_coinduced_action;
                    RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
        SUBGOAL_THEN
        `(@x:K. x IN X) IN group_carrier G /\
         (@x:K. x IN Y) IN group_carrier G /\
         right_coset G N (@x:K. x IN X) = X /\
         right_coset G (N:K->bool) (@x:K. x IN Y) = Y`
        STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
        `group_mul (quotient_group G N) X Y IN
         group_carrier(quotient_group G (N:K->bool))`
        ASSUME_TAC THENL
         [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
        `group_mul (quotient_group G N) X Y =
         right_coset G (N:K->bool) (group_mul G (@x:K. x IN X) (@x. x IN Y))`
        ASSUME_TAC THENL
        [MP_TAC(ISPECL [`G:K group`; `N:K->bool`; `@x:K. x IN X`;
                        `@x:K. x IN Y`] QUOTIENT_GROUP_MUL) THEN
         ASM_REWRITE_TAC[];
         ALL_TAC] THEN
        ASM_REWRITE_TAC[RESTRICTION]) THEN (CONV_TAC SYM_CONV THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "group_invariants"
                                   with Failure _ -> false)) (concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "right_coset"
                                   with Failure _ -> false)) (concl th))) THEN
        ASM_SIMP_TAC[GROUP_MUL] THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT];
          CONV_TAC SELECT_CONV THEN
          EXISTS_TAC `group_mul G (@x:K. x IN X) (@x. x IN Y)` THEN
          MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN ASM_SIMP_TAC[GROUP_MUL]]) THEN
      (REWRITE_TAC[IN_SING] THEN ASM_REWRITE_TAC[])];
    ALL_TAC]) THEN
    (SUBGOAL_THEN
     `!h:(K->bool)->B.
        h IN cartesian_product (group_carrier(quotient_group G (N:K->bool)))
               (\x. group_carrier(FST(M:B group#(A->B->B))))
        ==> RESTRICTION (group_carrier G) (\x:K. h(right_coset G N x)) IN
            group_invariants (subgroup_generated G N)
              (C1:(K->B)group#(A->(K->B)->K->B)) (group_coinduced_action G) /\
            RESTRICTION (group_carrier(quotient_group G N))
              (\X:K->bool. RESTRICTION (group_carrier G)
                             (\x:K. h(right_coset G N x)) (@x. x IN X)) = h`
    ASSUME_TAC THENL
     [X_GEN_TAC `h:(K->bool)->B` THEN
      DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM; IN_SING;
                        RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
        REPEAT CONJ_TAC THENL
         [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
          FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
            `!i. i IN group_carrier(quotient_group G (N:K->bool))
                 ==> (h:(K->bool)->B) i IN
                   group_carrier(FST(M:B group#(A->B->B)))`)) THEN
          ASM_SIMP_TAC[];
          MAP_EVERY X_GEN_TAC [`y:K`; `x:K`] THEN
          DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
          ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID; RESTRICTION];
          X_GEN_TAC `m:K` THEN DISCH_TAC THEN
          REWRITE_TAC[group_coinduced_action; RESTRICTION_EXTENSION] THEN
          X_GEN_TAC `x:K` THEN DISCH_TAC THEN
          SUBGOAL_THEN `(m:K) IN group_carrier G` ASSUME_TAC THENL
           [ASM SET_TAC[]; ALL_TAC] THEN
          ASM_SIMP_TAC[RESTRICTION; GROUP_MUL]];
        ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN
        X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `(@x:K. x IN X) IN group_carrier G /\
          right_coset G (N:K->bool) (@x:K. x IN X) = X`
        STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[RESTRICTION]];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
     `!f:K->B.
        f IN group_invariants (subgroup_generated G (N:K->bool))
               (C1:(K->B)group#(A->(K->B)->K->B)) (group_coinduced_action G)
        ==> RESTRICTION (group_carrier G)
              (\x:K. RESTRICTION (group_carrier(quotient_group G N))
                       (\X:K->bool. f(@x. x IN X)) (right_coset G N x)) = f`
    ASSUME_TAC THENL
     [X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `EXTENSIONAL (group_carrier G) (f:K->B)` ASSUME_TAC THENL
       [UNDISCH_TAC
         `(f:K->B) IN group_invariants (subgroup_generated G (N:K->bool))
            (C1:(K->B)group#(A->(K->B)->K->B)) (group_coinduced_action G)` THEN
        ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN SIMP_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN
      X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `right_coset G (N:K->bool) x IN group_carrier(quotient_group G N)`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "group_invariants"
                                 with Failure _ -> false)) (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "right_coset"
                                 with Failure _ -> false)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:K` THEN
      MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
    (MP_TAC(ISPECL
     [`r:A ring`; `quotient_group G (N:K->bool)`;
      `(subgroup_generated (FST(C1:(K->B)group#(A->(K->B)->K->B)))
          (group_invariants (subgroup_generated G (N:K->bool)) C1
             (group_coinduced_action G)),SND C1)`;
      `group_quotient_action (group_coinduced_action (G:K group):
         K->(K->B)->K->B)`;
      `group_coinduced (quotient_group G (N:K->bool))
         {group_id(quotient_group G N)} (M:B group#(A->B->B))
         (\g:K->bool x:B. x)`;
      `group_coinduced_action (quotient_group G (N:K->bool)):
         (K->bool)->((K->bool)->B)->(K->bool)->B`;
      `\f:K->B. RESTRICTION (group_carrier(quotient_group G (N:K->bool)))
          (\X:K->bool. f(@x. x IN X))`;
      `\h:(K->bool)->B. RESTRICTION (group_carrier G)
          (\x:K. h(right_coset G (N:K->bool) x))`;
      `n:num`] MODULE_ISOMORPHISMS_GROUP_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL
     [ALL_TAC;
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISMS_IMP_ISOMORPHISM) THEN
      REWRITE_TAC[MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM]]) THEN
    (REWRITE_TAC[FST] THEN
    MATCH_MP_TAC(TAUT `p /\ q /\ r /\ (p /\ q /\ r /\ t /\ u ==> s) /\ t /\ u
                       ==> p /\ q /\ r /\ s /\ t /\ u`) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      (STRIP_TAC THEN MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_INVERSE THEN
        EXISTS_TAC
         `\f:K->B. RESTRICTION (group_carrier(quotient_group G (N:K->bool)))
                               (\X:K->bool. f(@x. x IN X))` THEN
        REWRITE_TAC[FST] THEN REPEAT CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM ACCEPT_TAC;
         C3_TAC THEN CN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
         X_GEN_TAC `y:(K->bool)->B` THEN STRIP_TAC THEN
         L1M_TAC THEN ASM_REWRITE_TAC[];
         FIRST_ASSUM ACCEPT_TAC]);
      (CN_TAC THEN FIRST_ASSUM ACCEPT_TAC);
      (C3_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `y:(K->bool)->B` THEN STRIP_TAC THEN L1A_TAC)])) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `G:K group`; `zmodule(FST(M:B group#(A->B->B)))`;
    `N:K->bool`; `n:num`] modules) THEN
  ASM_REWRITE_TAC[MODULE_ZMODULE] THEN
  SUBGOAL_THEN
   `module_on
     (group_coinduced G {group_id G} (zmodule(FST(M:B group#(A->B->B))))
                      (\g:K x:B. x))
     (group_invariants (subgroup_generated G N)
       (group_coinduced G {group_id G} (zmodule(FST M)) (\g:K x:B. x))
       (group_coinduced_action G)) =
    (FST(module_on
          (group_coinduced G {group_id G} M (\g:K x:B. x))
          (group_invariants (subgroup_generated G N)
            (group_coinduced G {group_id G} M (\g:K x:B. x))
            (group_coinduced_action G))),
     SND(group_coinduced G {group_id G} (zmodule(FST M)) (\g:K x:B. x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[module_on; product_module; group_invariants;
                group_coinduced; zmodule; FST; SND];
    REWRITE_TAC[GROUP_COHOMOLOGY_ANY_SCALARS]]);;

(* ------------------------------------------------------------------------- *)
(* Dimension shifting. A G-module M and its dimension shift                  *)
(* M_1 = Coind M / M (group_dimension_shift of Algebra/group_modules.ml)     *)
(* form a short exact sequence of G-modules                                  *)
(*                                                                           *)
(*   0 -> M -> Coind M -> M_1 -> 0.                                          *)
(*                                                                           *)
(* Since the cohomology of Coind M is trivial in positive degrees, the       *)
(* connecting homomorphism from H^n(M_1) to H^(n+1)(M) is onto for all n,    *)
(* and for n >= 1 it is an isomorphism.                                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_DIMENSION_SHIFT = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> (!n. module_epimorphism r
                  (group_cohomology G (group_dimension_shift G M act)
                                      (group_dimension_shift_action G M act) n,
                   group_cohomology G M act (SUC n))
                  (group_connecting_map G
                    (M,group_coinduced G {group_id G} M (\g:K x:B. x))
                    (act,group_coinduced_action G)
                    (group_coinduced_embedding G act,
                     group_dimension_shift_projection G M act) n)) /\
            (!n. ~(n = 0)
                 ==> module_isomorphism r
                      (group_cohomology G (group_dimension_shift G M act)
                                    (group_dimension_shift_action G M act) n,
                       group_cohomology G M act (SUC n))
                      (group_connecting_map G
                        (M,group_coinduced G {group_id G} M (\g:K x:B. x))
                        (act,group_coinduced_action G)
                        (group_coinduced_embedding G act,
                         group_dimension_shift_projection G M act) n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP GROUP_DIMENSION_SHIFT_SHORT_EXACT) THEN
  SUBGOAL_THEN
   `!n. trivial_group
         (FST(group_cohomology G
               (group_coinduced G {group_id G} (M:B group#(A->B->B))
                                (\g:K x:B. x))
               (group_coinduced_action G) (SUC n)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC TRIVIAL_GROUP_COHOMOLOGY_COINDUCED THEN
    ASM_REWRITE_TAC[NOT_SUC];
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `n:num` THENL
   [MATCH_MP_TAC MODULE_EPIMORPHISM_GROUP_CONNECTING_MAP;
    DISCH_TAC THEN MATCH_MP_TAC MODULE_ISOMORPHISM_GROUP_CONNECTING_MAP] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TRIVIAL_GROUP_COHOMOLOGY_COINDUCED THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Shapiro's lemma. For a subgroup h of G and an h-module M, evaluation at   *)
(* the identity is a linear map from the co-induced module                   *)
(* Coind M = group_coinduced G h M act to M that is compatible with the      *)
(* inclusion of h in G; this compatible pair induces                         *)
(* group_shapiro_map G h M act n from H^n(G,Coind M) to H^n(h,M), r-linear,  *)
(* sending the class of c to the class of t |-> c(t)(1), and natural in M.   *)
(* It is an isomorphism of modules in every degree, by induction on the      *)
(* degree. In degree 0 this is the description of the invariants of Coind M. *)
(* In degree 1, a 1-cocycle c of h is the image of the cocycle               *)
(* g |-> (x |-> c(eta(x g)) - c(eta(x))), where eta =                        *)
(* group_subgroup_part G h is the h-part of an element for a right           *)
(* transversal of h, with eta(y z) = y eta(z) for y in h; and a cocycle      *)
(* whose image is a coboundary is one. The step from degree n to n + 1 is by *)
(* dimension shifting: co-induction is exact, the module co-induced to G     *)
(* from the module that is co-induced from the trivial subgroup of h has     *)
(* trivial cohomology in positive degrees, and the Shapiro maps commute with *)
(* the connecting homomorphisms of the shifting sequence of M and of the     *)
(* sequence co-induced from it.                                              *)
(* ------------------------------------------------------------------------- *)

let group_shapiro_map = new_definition
 `group_shapiro_map (G:K group) h (M:B group#(A->B->B)) (act:K->B->B) n =
        group_compatible_cohomology_map (subgroup_generated G h) M act n
         (\x:K. x) (\f:K->B. f(group_id G))`;;

let GROUP_SHAPIRO_MAP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h n.
        h subgroup_of G /\ group_module r (subgroup_generated G h) M act
        ==> module_homomorphism r
             (group_cohomology G (group_coinduced G h M act)
                                 (group_coinduced_action G) n,
              group_cohomology (subgroup_generated G h) M act n)
             (group_shapiro_map G h M act n) /\
            !c. c IN group_cocycles G (group_coinduced G h M act)
                                    (group_coinduced_action G) n
                ==> group_shapiro_map G h M act n
                     (group_cohomology_class G (group_coinduced G h M act)
                                               (group_coinduced_action G) n
                       c) =
                    group_cohomology_class (subgroup_generated G h) M act n
                     (RESTRICTION (group_tuples (subgroup_generated G h) n)
                                  (\t. c t (group_id G)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[group_shapiro_map] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subgroup_generated (G:K group) h`; `G:K group`;
    `group_coinduced (G:K group) h (M:B group#(A->B->B)) (act:K->B->B)`;
    `group_coinduced_action (G:K group):K->(K->B)->(K->B)`;
    `M:B group#(A->B->B)`; `act:K->B->B`; `\x:K. x`;
    `\f:K->B. f(group_id G)`; `n:num`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
              MATCH_MP MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
  ASM_SIMP_TAC[GROUP_MODULE_COINDUCED; GROUP_HOMOMORPHISM_INCLUSION;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[group_compatible_cochain_map; o_DEF; ETA_AX]);;

let NATURALITY_GROUP_SHAPIRO_MAP = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C)) act' u n v.
        h subgroup_of G /\
        group_module r (subgroup_generated G h) M act /\
        group_module r (subgroup_generated G h) N act' /\
        group_module_homomorphism r (subgroup_generated G h) (M,N)
          (act,act') u /\
        v IN group_carrier(FST(group_cohomology G (group_coinduced G h M act)
                                  (group_coinduced_action G) n))
        ==> group_shapiro_map G h N act' n
             (group_cohomology_map G (group_coinduced G h N act')
               (group_coinduced_action G) n
               (\f. RESTRICTION (group_carrier G) (\x. u(f x))) v) =
            group_cohomology_map (subgroup_generated G h) N act' n u
             (group_shapiro_map G h M act n v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:C group#(A->C->C)`; `act':K->C->C`;
                 `u:B->C`]
    GROUP_MODULE_HOMOMORPHISM_COINDUCED) THEN
  ASM_REWRITE_TAC[group_module_homomorphism] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[group_module_homomorphism] o
    check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                     "group_module_homomorphism")) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `h:K->bool`] MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act':K->C->C`; `h:K->bool`]
                MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `h:K->bool`] GROUP_MODULE_COINDUCED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act':K->C->C`; `h:K->bool`] GROUP_MODULE_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP o
    check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
           "subgroup_of")) THEN
  REWRITE_TAC[group_shapiro_map; GROUP_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`;
    `group_coinduced (G:K group) h (M:B group#(A->B->B)) (act:K->B->B)`;
    `group_coinduced_action (G:K group):K->(K->B)->(K->B)`;
    `G:K group`; `group_coinduced (G:K group) h (N:C group#(A->C->C))
                  (act':K->C->C)`;
    `group_coinduced_action (G:K group):K->(K->C)->(K->C)`;
    `subgroup_generated G (h:K->bool)`; `N:C group#(A->C->C)`; `act':K->C->C`;
    `\x:K. x`; `\f. RESTRICTION (group_carrier G) (\x:K. (u:B->C)(f x))`;
    `\x:K. x`; `\f:K->C. f(group_id G)`; `n:num`; `v:((num->K)->K->B)->bool`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; GROUP_HOMOMORPHISM_INCLUSION];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`;
    `group_coinduced (G:K group) h (M:B group#(A->B->B)) (act:K->B->B)`;
    `group_coinduced_action (G:K group):K->(K->B)->(K->B)`;
    `subgroup_generated G (h:K->bool)`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `subgroup_generated G (h:K->bool)`; `N:C group#(A->C->C)`; `act':K->C->C`;
    `\x:K. x`; `\f:K->B. f(group_id G)`; `\x:K. x`; `u:B->C`; `n:num`;
    `v:((num->K)->K->B)->bool`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; GROUP_HOMOMORPHISM_INCLUSION] THEN
    ASM_SMT_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `G:K group`;
    `group_coinduced (G:K group) h (M:B group#(A->B->B)) (act:K->B->B)`;
    `group_coinduced_action (G:K group):K->(K->B)->(K->B)`] THEN
  ASM_REWRITE_TAC[o_THM; GROUP_HOMOMORPHISM_INCLUSION] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[o_DEF; GROUP_HOMOMORPHISM_INCLUSION];
    SIMP_TAC[RESTRICTION; GROUP_ID]]);;

(* Three identities in an abelian group, for the 1-cocycles of the two       *)
(* lemmas of degree 1 below.                                                 *)
let ABELIAN_GROUP_DIV_RULES = prove
 (`!G a b m p q:A.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
        m IN group_carrier G /\ p IN group_carrier G /\ q IN group_carrier G
        ==> group_mul G (group_mul G (group_mul G a (group_inv G m)) b) m =
            group_mul G b a /\
            group_mul G (group_mul G (group_mul G p q) m)
                        (group_inv G (group_mul G p m)) = q /\
            group_mul G (group_mul G p a) (group_inv G (group_mul G p b)) =
            group_mul G a (group_inv G b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abelian_group]) THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_mul G (group_mul G b (group_mul G a (group_inv G m))) (m:A)` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      GROUP_TAC];
    TRANS_TAC EQ_TRANS
     `group_mul G (group_mul G (group_mul G q p) m)
                  (group_inv G (group_mul G p (m:A)))` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      GROUP_TAC];
    TRANS_TAC EQ_TRANS
     `group_mul G (group_mul G a p) (group_inv G (group_mul G b (p:A)))` THEN
    CONJ_TAC THENL
     [BINOP_TAC THENL [ALL_TAC; AP_TERM_TAC] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      GROUP_TAC]]);;

(* The h-part of z: z = eta(z) w, where w is the element that @ chooses in   *)
(* the coset h z, or the identity for z in h.                                *)
let group_subgroup_part = new_definition
 `group_subgroup_part (G:K group) h z =
        group_mul G z (group_inv G (if z IN h then group_id G
                                    else @w. w IN right_coset G h z))`;;

let GROUP_SUBGROUP_PART = prove
 (`!G h:K->bool.
        h subgroup_of G
        ==> (!z. z IN group_carrier G ==> group_subgroup_part G h z IN h) /\
            (!y z. y IN h /\ z IN group_carrier G
                   ==> group_subgroup_part G h (group_mul G y z) =
                       group_mul G y (group_subgroup_part G h z)) /\
            (!y. y IN h ==> group_subgroup_part G h y = y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!y. y IN h ==> (y:K) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier G
        ==> ?y. y IN h /\
                (@w:K. w IN right_coset G h z) = group_mul G y z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(@w:K. w IN right_coset G h z) IN right_coset G h z` MP_TAC
    THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `z:K` THEN
      ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
      REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
      SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[group_subgroup_part] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:K` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID]; ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `y:K` STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(z:K) IN group_carrier G`)) THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                 GROUP_MUL_LID; GROUP_INV] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_INV];
    MAP_EVERY X_GEN_TAC [`y:K`; `z:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G y z IN h <=> (z:K) IN h` ASSUME_TAC THENL
     [EQ_TAC THEN DISCH_TAC THENL
       [SUBGOAL_THEN `z = group_mul G (group_inv G y) (group_mul G y (z:K))`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                       GROUP_MUL_LID];
          ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]];
        ASM_MESON_TAC[IN_SUBGROUP_MUL]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `right_coset G h (group_mul G y z) = right_coset G h (z:K)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; group_div] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID];
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_ID]; ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `y':K` STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(z:K) IN group_carrier G`)) THEN
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL];
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID]]);;

let GROUP_SHAPIRO_1_PREIMAGE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h cy.
        h subgroup_of G /\
        group_module r (subgroup_generated G h) M act /\
        cy IN group_cocycles (subgroup_generated G h) M act 1
        ==> ?c. c IN group_cocycles G (group_coinduced G h M act)
                                    (group_coinduced_action G) 1 /\
                RESTRICTION (group_tuples (subgroup_generated G h) 1)
                            (\t. c t (group_id G)) = cy`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `h:K->bool`] GROUP_MODULE_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `h:K->bool`] GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
              MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> concl th =
      `group_module r (subgroup_generated (G:K group) h) (M:B group#(A->B->B))
       (act:K->B->B)`)) THEN
  SUBGOAL_THEN `group_carrier (subgroup_generated (G:K group) h) = h`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN h ==> (y:K) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_SUBGROUP_PART) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP o
    check (fun th -> concl th =
      `group_module r (subgroup_generated (G:K group) h) (M:B group#(A->B->B))
       (act:K->B->B)`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `cy:(num->K)->B`] GROUP_COCYCLES_1_CROSSED) THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `cy:(num->K)->B`] GROUP_COCYCLES_1_ID) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN DISCH_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (RESTRICTION (group_carrier G)
             (\x:K. group_mul (FST(M:B group#(A->B->B)))
              ((cy:(num->K)->B)(\i:num. group_subgroup_part (G:K group) h
                                (group_mul G x g)))
              (group_inv (FST(M:B group#(A->B->B)))
               (cy(\i:num. group_subgroup_part (G:K group) h x))))) IN
          group_carrier(FST(group_coinduced (G:K group) h (M:B group#(A->B->B))
                            (act:K->B->B)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
      is_eq(concl th) && rhs(concl th) =
        `group_carrier(FST(group_coinduced (G:K group) h (M:B group#(A->B->B))
                           (act:K->B->B)))`)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
      MESON[IN] `!s (f:K->B). EXTENSIONAL s f <=> f IN EXTENSIONAL s`] THEN
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_INV] THEN
    MAP_EVERY X_GEN_TAC [`y:K`; `x:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G (group_mul G y x) g = group_mul G y
                  (group_mul G x (g:K))`
    SUBST1_TAC THENL [ASM_SMT_TAC[GROUP_MUL_ASSOC]; ALL_TAC] THEN
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC[GROUP_MUL] THEN
    MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`;
      `(act:K->B->B) y
       ((cy:(num->K)->B)(\i:num. group_subgroup_part (G:K group) h
                         (group_mul G x g)))`;
      `(act:K->B->B) y
       ((cy:(num->K)->B)(\i:num. group_subgroup_part (G:K group) h x))`;
      `(cy:(num->K)->B)(\i:num. y)`; `(cy:(num->K)->B)(\i:num. y)`;
      `(cy:(num->K)->B)(\i:num. y)`] ABELIAN_GROUP_DIV_RULES) THEN
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (group_tuples G 1)
     (\t:num->K. RESTRICTION (group_carrier G)
       (\x:K. group_mul (FST(M:B group#(A->B->B)))
          ((cy:(num->K)->B)
            (\i:num. group_subgroup_part (G:K group) h
                       (group_mul G x (t 0))))
          (group_inv (FST(M:B group#(A->B->B)))
            (cy(\i:num. group_subgroup_part (G:K group) h x)))))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `group_coinduced (G:K group) h (M:B group#(A->B->B))
                    (act:K->B->B)`; `(group_coinduced_action
                                      (G:K group):K->(K->B)->(K->B))`;
                   `RESTRICTION (group_tuples G 1)
                    (\t:num->K. (RESTRICTION (group_carrier G)
                                 (\x:K. group_mul (FST(M:B group#(A->B->B)))
                                  ((cy:(num->K)->B)(\i:num. group_subgroup_part
                                                    (G:K group) h
                                                    (group_mul G x (t 0))))
                                  (group_inv (FST(M:B group#(A->B->B)))
                                   (cy(\i:num. group_subgroup_part
                                       (G:K group) h x))))))`]
                  GROUP_COCYCLES_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_GROUP_COCHAINS] THEN
      MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN CONJ_TAC THENL
       [X_GEN_TAC `t:num->K` THEN REWRITE_TAC[IN_GROUP_TUPLES] THEN
        DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[ARITH_RULE `0 < 1`] THEN
        ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `(s:num->K) 0 = t 0` SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; REWRITE_TAC[]]];
      ALL_TAC] THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                RESTRICTION_IN_EXTENSIONAL] THEN
    SIMP_TAC[RESTRICTION; IN_GROUP_TUPLES; GROUP_MUL] THEN
    ASM_SIMP_TAC[] THEN MAP_EVERY X_GEN_TAC [`g1:K`; `g2:K`] THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[group_coinduced_action; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
    SUBGOAL_THEN `group_mul G x (group_mul G g1 g2) =
                  group_mul G (group_mul G x g1) (g2:K)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABELIAN_GROUP_DIV_TELESCOPE THEN
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC[GROUP_MUL];
    MATCH_MP_TAC GROUP_COCHAINS_1_EQ THEN
    MAP_EVERY EXISTS_TAC
      [`subgroup_generated (G:K group) h`; `M:B group#(A->B->B)`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(cy:(num->K)->B) IN
                  group_carrier(FST(group_cochains
                                    (subgroup_generated (G:K group) h)
                                    (M:B group#(A->B->B)) 1))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(cy:(num->K)->B) IN
                   group_cocycles (subgroup_generated (G:K group) h)
                     (M:B group#(A->B->B)) (act:K->B->B) 1` THEN
      SIMP_TAC[group_cocycles; group_kernel; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`subgroup_generated (G:K group) h`;
                     `M:B group#(A->B->B)`; `1`;
        `RESTRICTION (group_tuples (subgroup_generated (G:K group) h) 1)
          (\t. RESTRICTION (group_tuples G 1)
           (\t:num->K. (RESTRICTION (group_carrier G)
                        (\x:K. group_mul (FST(M:B group#(A->B->B)))
                         ((cy:(num->K)->B)(\i:num. group_subgroup_part
                                           (G:K group) h
                                           (group_mul G x (t 0))))
                         (group_inv (FST(M:B group#(A->B->B)))
                          (cy(\i:num. group_subgroup_part
                              (G:K group) h x)))))) t
                           (group_id G))`] IN_GROUP_COCHAINS) THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RESTRICTION_GROUP_COCHAIN THEN CONJ_TAC THENL
       [X_GEN_TAC `t:num->K` THEN REWRITE_TAC[IN_GROUP_TUPLES] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
        REWRITE_TAC[ARITH_RULE `0 < 1`] THEN DISCH_TAC THEN
        SUBGOAL_THEN `(t:num->K) IN group_tuples G 1` ASSUME_TAC THENL
         [REWRITE_TAC[IN_GROUP_TUPLES; ARITH_RULE `i < 1 <=> i = 0`] THEN
          ASM_SIMP_TAC[];
          ALL_TAC] THEN
        FIRST_ASSUM(MP_TAC o SPEC `(t:num->K) 0` o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t ->
                 try fst(dest_const t) = "group_subgroup_part"
                 with _ -> false)) (concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "group_coinduced"
                                   with _ -> false)) (concl th))) THEN
        MODULE_PLAIN_DEEP_ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM;
                                       IN_CARTESIAN_PRODUCT; GROUP_ID;
                                       GROUP_MUL; GROUP_INV; GROUP_MUL_LID];
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `(s:num->K) IN group_tuples G 1 <=> (t:num->K) IN
                      group_tuples G 1`
        ASSUME_TAC THENL
         [MATCH_MP_TAC GROUP_TUPLES_AGREE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN
        SUBGOAL_THEN `(s:num->K) 0 = t 0` SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; REWRITE_TAC[]]];
      ALL_TAC] THEN
    X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\i:num. (y:K)) IN group_tuples
                  (subgroup_generated (G:K group) h) 1 /\
                  (\i:num. (y:K)) IN group_tuples G 1` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_GROUP_TUPLES]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_ID; GROUP_MUL_LID] THEN
    SUBGOAL_THEN `group_id G IN (h:K->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_SUBGROUP_ID]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID]]);;

let GROUP_SHAPIRO_1_KERNEL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h c m.
        h subgroup_of G /\
        group_module r (subgroup_generated G h) M act /\
        c IN group_cocycles G (group_coinduced G h M act)
                            (group_coinduced_action G) 1 /\
        m IN group_carrier(FST M) /\
        (!y. y IN h
             ==> c(\i:num. y) (group_id G) = group_div (FST M) (act y m) m)
        ==> c IN group_coboundaries G (group_coinduced G h M act)
                                    (group_coinduced_action G) 1`,
  PURE_REWRITE_TAC[group_div] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `h:K->bool`] GROUP_MODULE_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `h:K->bool`] GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
              MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> concl th =
      `group_module r (subgroup_generated (G:K group) h) (M:B group#(A->B->B))
       (act:K->B->B)`)) THEN
  SUBGOAL_THEN `group_carrier (subgroup_generated (G:K group) h) = h`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN h ==> (y:K) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP o
    check (fun th -> concl th =
      `group_module r (subgroup_generated (G:K group) h) (M:B group#(A->B->B))
       (act:K->B->B)`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `group_coinduced (G:K group) h (M:B group#(A->B->B))
                  (act:K->B->B)`; `(group_coinduced_action
                                    (G:K group):K->(K->B)->(K->B))`;
                 `(c:(num->K)->K->B)`]
                GROUP_COCYCLES_1_CROSSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> EXTENSIONAL (group_carrier G) ((c:(num->K)->K->B) (\i:num. x)) /\
            (!z. z IN group_carrier G
                 ==> (c:(num->K)->K->B) (\i:num. x) z IN
                   group_carrier(FST(M:B group#(A->B->B)))) /\
            (!y. y IN h
                 ==> (c:(num->K)->K->B) (\i:num. x) y =
                     (act:K->B->B) y ((c:(num->K)->K->B) (\i:num. x)
                                      (group_id G)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`;
                   `(c:(num->K)->K->B) (\i:num. x)`]
                  IN_GROUP_COINDUCED) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC
     [MESON[IN] `!s (f:K->B). EXTENSIONAL s f <=> f IN EXTENSIONAL s`] THEN
    X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`y:K`; `group_id G:K`]) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G
          ==> (c:(num->K)->K->B) (\i:num. group_mul G x y) (group_id G) =
              group_mul (FST(M:B group#(A->B->B)))
                ((c:(num->K)->K->B) (\i:num. x) (group_id G))
                               ((c:(num->K)->K->B) (\i:num. y) x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_REWRITE_TAC[group_coinduced_action] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_ID; GROUP_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_COBOUNDARIES_1_POINTWISE THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `RESTRICTION (group_carrier G)
      (\x:K. group_mul (FST(M:B group#(A->B->B)))
       ((c:(num->K)->K->B) (\i:num. x) (group_id G)) (m:B))`] THEN
  ASM_REWRITE_TAC[group_div] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(c:(num->K)->K->B) IN group_cocycles G
                 (group_coinduced (G:K group) h (M:B group#(A->B->B))
                  (act:K->B->B)) ((group_coinduced_action
                                   (G:K group):K->(K->B)->(K->B))) 1` THEN
    SIMP_TAC[group_cocycles; group_kernel; IN_ELIM_THM];
    FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
      is_eq(concl th) && rhs(concl th) =
        `group_carrier(FST(group_coinduced (G:K group) h (M:B group#(A->B->B))
                           (act:K->B->B)))`)) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
      MESON[IN] `!s (f:K->B). EXTENSIONAL s f <=> f IN EXTENSIONAL s`] THEN
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_ID] THEN
    MAP_EVERY X_GEN_TAC [`y:K`; `x:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(c:(num->K)->K->B) (\i:num. x) y = (act:K->B->B) y
      ((c:(num->K)->K->B) (\i:num. x) (group_id G))`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `(act:K->B->B) y m`;
                   `(act:K->B->B) y
                    ((c:(num->K)->K->B) (\i:num. x) (group_id G))`; `m:B`;
                   `m:B`; `m:B`] ABELIAN_GROUP_DIV_RULES) THEN
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC[GROUP_ID];
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[group_coinduced_action] THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[RESTRICTION_UNIQUE] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_ID] THEN
    MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `m:B`; `m:B`; `m:B`;
                   `(c:(num->K)->K->B) (\i:num. x) (group_id G)`;
                   `(c:(num->K)->K->B) (\i:num. g) x`]
                  ABELIAN_GROUP_DIV_RULES) THEN
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC[GROUP_ID]]);;

let TRIVIAL_GROUP_COHOMOLOGY_COINDUCED_COINDUCED = prove
 (`!r G h (M:B group#(A->B->B)) (act:K->B->B) n.
        h subgroup_of G /\ group_module r (subgroup_generated G h) M act /\
        ~(n = 0)
        ==> trivial_group(FST(group_cohomology G
              (group_coinduced G h
                (group_coinduced (subgroup_generated G h)
                   {group_id(subgroup_generated G h)} M (\g:K x:B. x))
                (group_coinduced_action (subgroup_generated G h)))
              (group_coinduced_action G) n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module r (M:B group#(A->B->B))` ASSUME_TAC THENL
   [ASM_MESON_TAC[group_module]; ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  SUBGOAL_THEN
   `group_module r (subgroup_generated G h)
      (group_coinduced (subgroup_generated G h) {group_id G}
         (M:B group#(A->B->B)) (\g:K x:B. x))
      (group_coinduced_action (subgroup_generated G h))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`]
      GROUP_DIMENSION_SHIFT_SHORT_EXACT) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module r G
      (group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))
      (group_coinduced_action G)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_COINDUCED THEN
    ASM_SIMP_TAC[TRIVIAL_SUBGROUP_OF; GROUP_MODULE_TRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module r G
      (group_coinduced G h
        (group_coinduced (subgroup_generated G h) {group_id G}
           (M:B group#(A->B->B)) (\g:K x:B. x))
        (group_coinduced_action (subgroup_generated G h)))
      (group_coinduced_action G)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_COINDUCED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `n:num`]
    TRIVIAL_GROUP_COHOMOLOGY_COINDUCED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN);
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(q <=> p) ==> p ==> q`) THEN
  MATCH_MP_TAC ISOMORPHIC_GROUP_TRIVIALITY THEN
  MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_ISOMORPHIC THEN
  EXISTS_TAC
   `group_cohomology_map G
      (group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x))
      (group_coinduced_action G) n
      (\ff:K->K->B. RESTRICTION (group_carrier G)
                     (\x. ff x (group_id G)))` THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM THEN
  EXISTS_TAC `r:A ring` THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_IMP_ISOMORPHISM THEN
  EXISTS_TAC
   `group_cohomology_map G
      (group_coinduced G h
        (group_coinduced (subgroup_generated G h) {group_id G}
           (M:B group#(A->B->B)) (\g:K x:B. x))
        (group_coinduced_action (subgroup_generated G h)))
      (group_coinduced_action G) n
      (\w:K->B. RESTRICTION (group_carrier G)
                 (\x. RESTRICTION h (\z. w(group_mul G z x))))` THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_GROUP_COHOMOLOGY_MAP THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G h) = (h:K->bool) /\
    group_mul (subgroup_generated G h) = group_mul G /\
    group_id (subgroup_generated G h) = group_id G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                 `M:B group#(A->B->B)`; `\g:K x:B. x`; `{group_id G:K}`]
    GROUP_COINDUCED) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `group_id (subgroup_generated G h) = group_id (G:K group)`))
      THEN REWRITE_TAC[TRIVIAL_SUBGROUP_OF];
      MATCH_MP_TAC GROUP_MODULE_TRIVIAL THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[IN_SING] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `group_coinduced (subgroup_generated G h) {group_id G}
                    (M:B group#(A->B->B)) (\g:K x:B. x)`;
                 `group_coinduced_action (subgroup_generated G (h:K->bool)):
                    K->(K->B)->(K->B)`; `h:K->bool`] GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `\g:K x:B. x`; `{group_id G:K}`] GROUP_COINDUCED) THEN
  ASM_SIMP_TAC[TRIVIAL_SUBGROUP_OF; GROUP_MODULE_TRIVIAL; IN_SING] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[group_module_homomorphism; module_homomorphism;
                  GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                  IN_CARTESIAN_PRODUCT; group_coinduced_action] THEN
  SUBGOAL_THEN `(h:K->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `group_id G IN (h:K->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!z x:K. z IN h /\ x IN group_carrier G
                        ==> group_mul G z x IN group_carrier G`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RESTRICTION] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL];
    GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RESTRICTION] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION; IN_SUBGROUP_MUL;
                 GROUP_MUL_ASSOC] THENL
     [SUBGOAL_THEN `(x':K) IN group_carrier G`
       (fun th -> REWRITE_TAC[MATCH_MP GROUP_MUL_LID th]) THEN
      ASM SET_TAC[];
      X_GEN_TAC `z:K` THEN DISCH_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM SET_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION; GROUP_MUL] THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM SET_TAC[];
    X_GEN_TAC `ff:K->K->B` THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:K` THEN
    REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `z:K` THEN
    REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[GROUP_MUL; RESTRICTION; IN_SUBGROUP_ID; GROUP_MUL_LID];
    X_GEN_TAC `w:K->B` THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:K` THEN
    REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; IN_SUBGROUP_ID; GROUP_MUL_LID]]);;

let GROUP_SHAPIRO = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h n.
        h subgroup_of G /\ group_module r (subgroup_generated G h) M act
        ==> module_isomorphism r
             (group_cohomology G (group_coinduced G h M act)
                                 (group_coinduced_action G) n,
              group_cohomology (subgroup_generated G h) M act n)
             (group_shapiro_map G h M act n)`,
  let head s tm =
    try fst(dest_const(fst(strip_comb tm))) = s with Failure _ -> false in
  let degree_0 = prove
   (`!r G (M:B group#(A->B->B)) (act:K->B->B) h.
          h subgroup_of G /\ group_module r (subgroup_generated G h) M act
          ==> module_isomorphism r
               (group_cohomology G (group_coinduced G h M act)
                                   (group_coinduced_action G) 0,
                group_cohomology (subgroup_generated G h) M act 0)
               (group_shapiro_map G h M act 0)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_COINDUCED) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_COINDUCED) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`; `0`] GROUP_SHAPIRO_MAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM; MODULE_GROUP_COHOMOLOGY;
                 GROUP_MODULE_COINDUCED] THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[group_homomorphism] o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> can (find_term (fun t -> try fst(dest_const t) =
        "group_shapiro_map" with _ -> false)) (concl th) &&
        not (is_forall(concl th)))) THEN
    ASM_REWRITE_TAC[GROUP_ISOMORPHISM_ALT] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `group_coinduced (G:K group) h (M:B group#(A->B->B))
                    (act:K->B->B)`; `(group_coinduced_action
                                      (G:K group):K->(K->B)->(K->B))`; `0`]
                  CARRIER_GROUP_COHOMOLOGY) THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`;
                   `M:B group#(A->B->B)`; `act:K->B->B`;
                   `0`] CARRIER_GROUP_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `group_coinduced (G:K group) h (M:B group#(A->B->B))
                    (act:K->B->B)`; `(group_coinduced_action
                                      (G:K group):K->(K->B)->(K->B))`; `0`]
                  GROUP_COHOMOLOGY_CLASS_CLAUSES) THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`;
                   `M:B group#(A->B->B)`; `act:K->B->B`;
                   `0`] GROUP_COHOMOLOGY_CLASS_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `group_coinduced (G:K group) h (M:B group#(A->B->B))
                    (act:K->B->B)`; `(group_coinduced_action
                                      (G:K group):K->(K->B)->(K->B))`]
                  GROUP_COCYCLES_0) THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`;
                   `M:B group#(A->B->B)`; `act:K->B->B`]
                  GROUP_COCYCLES_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `Y:((num->K)->B)->bool` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `X:((num->K)->K->B)->bool`
         (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
        DISCH_THEN(X_CHOOSE_THEN `c:(num->K)->K->B`
         (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
        DISCH_THEN(X_CHOOSE_THEN `u:K->B`
                   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
        MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                       `act:K->B->B`; `h:K->bool`; `u:K->B`]
                      GROUP_INVARIANTS_COINDUCED) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
        EXISTS_TAC `\t:num->K. (u:K->B)(group_id G)` THEN CONJ_TAC THENL
         [EXISTS_TAC `(u:K->B)(group_id G)` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `\t:num->K. (u:K->B)` o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "group_shapiro_map"
                                   with _ -> false)) (concl th))) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN EXISTS_TAC `u:K->B` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM; RESTRICTION; GROUP_TUPLES_0; IN_UNIV];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:(num->K)->B`
                 (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
      DISCH_THEN(X_CHOOSE_THEN `m:B`
                 (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                     `act:K->B->B`; `h:K->bool`;
                     `RESTRICTION (group_carrier G) (\x:K. m:B)`]
                    GROUP_INVARIANTS_COINDUCED) THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_ID] THEN DISCH_TAC THEN
      EXISTS_TAC
       `group_cohomology_class G
         (group_coinduced (G:K group) h (M:B group#(A->B->B)) (act:K->B->B))
         (group_coinduced_action (G:K group):K->(K->B)->(K->B)) 0
         (\t:num->K. RESTRICTION (group_carrier G) (\x:K. m:B))` THEN
      CONJ_TAC THENL
       [ALL_TAC;
        EXISTS_TAC `\t:num->K. RESTRICTION (group_carrier G) (\x:K. m:B)` THEN
        REWRITE_TAC[] THEN
        EXISTS_TAC `RESTRICTION (group_carrier G) (\x:K. m:B)` THEN
        ASM_REWRITE_TAC[]] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
                    `\t:num->K. RESTRICTION (group_carrier G) (\x:K. m:B)` o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "group_shapiro_map"
                                   with _ -> false)) (concl th))) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `RESTRICTION (group_carrier G) (\x:K. m:B)` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION; GROUP_TUPLES_0; IN_UNIV] THEN
      ASM_SIMP_TAC[GROUP_ID];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `X:((num->K)->K->B)->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (X_CHOOSE_THEN `c:(num->K)->K->B`
          (CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:K->B` STRIP_ASSUME_TAC)
                           ASSUME_TAC))
        MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                     `act:K->B->B`; `h:K->bool`; `u:K->B`]
                    GROUP_INVARIANTS_COINDUCED) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
      FIRST_ASSUM(MP_TAC o SPEC `\t:num->K. (u:K->B)` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "group_shapiro_map"
                                 with _ -> false)) (concl th))) THEN
      ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN EXISTS_TAC `u:K->B` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GROUP_TUPLES_0; RESTRICTION_UNIV] THEN
      SUBGOAL_THEN `(\t:num->K. (u:K->B)(group_id G)) IN group_cocycles
                    (subgroup_generated (G:K group) h) (M:B group#(A->B->B))
                    (act:K->B->B) 0` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXISTS_TAC `(u:K->B)(group_id G)` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(\t:num->K. u:K->B) IN group_cocycles G
                    (group_coinduced (G:K group) h (M:B group#(A->B->B))
                     (act:K->B->B)) ((group_coinduced_action
                                      (G:K group):K->(K->B)->(K->B))) 0`
        ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXISTS_TAC `u:K->B` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[group_coboundaries; IN_SING] THEN
      MP_TAC(ISPECL [`subgroup_generated (G:K group) h`;
                     `M:B group#(A->B->B)`; `0`]
                    GROUP_COCHAINS) THEN
      MP_TAC(ISPECL [`G:K group`;
                     `group_coinduced (G:K group) h (M:B group#(A->B->B))
                      (act:K->B->B)`; `0`] GROUP_COCHAINS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
      ASM_REWRITE_TAC[GROUP_TUPLES_0; RESTRICTION_UNIV] THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_UNIV] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
          `RESTRICTION (group_carrier G) (\x:K. (u:K->B)(group_id G)) =
           u`)) THEN
      ASM_REWRITE_TAC[RESTRICTION]]) in
  let degree_1 = prove
   (`!r G (M:B group#(A->B->B)) (act:K->B->B) h.
          h subgroup_of G /\ group_module r (subgroup_generated G h) M act
          ==> module_isomorphism r
               (group_cohomology G (group_coinduced G h M act)
                                   (group_coinduced_action G) 1,
                group_cohomology (subgroup_generated G h) M act 1)
               (group_shapiro_map G h M act 1)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_COINDUCED) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`; `1`] GROUP_SHAPIRO_MAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> is_conj(concl th) &&
      can (find_term ((=) `h subgroup_of (G:K group)`)) (concl th))) THEN
    SUBGOAL_THEN `group_carrier (subgroup_generated (G:K group) h) = h`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. c IN group_cocycles G
      (group_coinduced (G:K group) h (M:B group#(A->B->B)) (act:K->B->B))
      ((group_coinduced_action (G:K group):K->(K->B)->(K->B))) 1
          ==> RESTRICTION (group_tuples (subgroup_generated (G:K group) h) 1)
            (\t. c t (group_id G)) IN group_cocycles
            (subgroup_generated (G:K group) h) (M:B group#(A->B->B))
            (act:K->B->B) 1`
    ASSUME_TAC THENL
     [X_GEN_TAC `c:(num->K)->K->B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`;
                     `G:K group`;
                     `group_coinduced (G:K group) h (M:B group#(A->B->B))
                      (act:K->B->B)`; `(group_coinduced_action
                                        (G:K group):K->(K->B)->(K->B))`;
                     `M:B group#(A->B->B)`; `act:K->B->B`; `\x:K. x`;
                     `\f:K->B. f(group_id G)`; `1`; `c:(num->K)->K->B`]
                    GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES) THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INCLUSION] THEN
      REWRITE_TAC[group_compatible_cochain_map; o_DEF; ETA_AX];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM; MODULE_GROUP_COHOMOLOGY;
                 GROUP_MODULE_COINDUCED] THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[group_homomorphism] o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> can (find_term (fun t -> try fst(dest_const t) =
        "group_shapiro_map" with _ -> false)) (concl th) &&
        not (is_forall(concl th)))) THEN
    ASM_REWRITE_TAC[GROUP_ISOMORPHISM_ALT] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC I [GSYM SUBSET_ANTISYM_EQ] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`;
                     `M:B group#(A->B->B)`; `act:K->B->B`;
                     `1`] CARRIER_GROUP_COHOMOLOGY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN
      X_GEN_TAC `cy:(num->K)->B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                     `act:K->B->B`; `h:K->bool`; `cy:(num->K)->B`]
                    GROUP_SHAPIRO_1_PREIMAGE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:(num->K)->K->B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `group_cohomology_class G
         (group_coinduced (G:K group) h (M:B group#(A->B->B)) (act:K->B->B))
         (group_coinduced_action (G:K group):K->(K->B)->(K->B)) 1
         (c:(num->K)->K->B)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                       `group_coinduced (G:K group) h (M:B group#(A->B->B))
                        (act:K->B->B)`; `(group_coinduced_action
                                          (G:K group):K->(K->B)->(K->B))`; `1`]
                      CARRIER_GROUP_COHOMOLOGY) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `c:(num->K)->K->B` THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `group_coinduced (G:K group) h (M:B group#(A->B->B))
                    (act:K->B->B)`; `(group_coinduced_action
                                      (G:K group):K->(K->B)->(K->B))`; `1`]
                  CARRIER_GROUP_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `group_coinduced (G:K group) h (M:B group#(A->B->B))
                    (act:K->B->B)`; `(group_coinduced_action
                                      (G:K group):K->(K->B)->(K->B))`; `1`]
                  GROUP_COHOMOLOGY_CLASS_CLAUSES) THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:K group) h`;
                   `M:B group#(A->B->B)`; `act:K->B->B`;
                   `1`] GROUP_COHOMOLOGY_CLASS_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `X:((num->K)->K->B)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `c:(num->K)->K->B` STRIP_ASSUME_TAC) MP_TAC) THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP GROUP_COBOUNDARIES_1 th]) o
      check (fun th -> concl th =
        `group_module r (subgroup_generated (G:K group) h)
                        (M:B group#(A->B->B)) (act:K->B->B)`)) THEN
    ASM_REWRITE_TAC[principal_crossed_homomorphisms; group_div; IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC GROUP_SHAPIRO_1_KERNEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `m:B`] THEN
    ASM_REWRITE_TAC[group_div] THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `y:K` o check (fun th -> is_eq(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "RESTRICTION"
                               with _ -> false)) (lhs(concl th)))) THEN
    ASM_SIMP_TAC[RESTRICTION; IN_GROUP_TUPLES]) in
  let low = prove
   (`!r G (M:B group#(A->B->B)) (act:K->B->B) h n.
          h subgroup_of G /\ group_module r (subgroup_generated G h) M act /\
          n <= 1
          ==> module_isomorphism r
               (group_cohomology G (group_coinduced G h M act)
                                   (group_coinduced_action G) n,
                group_cohomology (subgroup_generated G h) M act n)
               (group_shapiro_map G h M act n)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REWRITE_TAC[ARITH_RULE `(n:num) <= 1 <=> n = 0 \/ n = 1`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[degree_0; degree_1]) in
  let shift = prove
   (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (Q:C group#(A->C->C))
      (actq:K->C->C) v n.
          h subgroup_of G /\ group_module r (subgroup_generated G h) M act /\
          group_module r (subgroup_generated G h) Q actq /\
          group_module_homomorphism r (subgroup_generated G h)
           (group_coinduced (subgroup_generated G h)
              {group_id(subgroup_generated G h)} M (\g:K x:B. x),Q)
           (group_coinduced_action (subgroup_generated G h),actq) v /\
          short_exact_module_sequence r
           (M,group_coinduced (subgroup_generated G h)
                {group_id(subgroup_generated G h)} M (\g:K x:B. x),Q)
           (group_coinduced_embedding (subgroup_generated G h) act,v) /\
          ~(n = 0) /\
          module_isomorphism r
           (group_cohomology G (group_coinduced G h Q actq)
                               (group_coinduced_action G) n,
            group_cohomology (subgroup_generated G h) Q actq n)
           (group_shapiro_map G h Q actq n)
          ==> module_isomorphism r
               (group_cohomology G (group_coinduced G h M act)
                                   (group_coinduced_action G) (SUC n),
                group_cohomology (subgroup_generated G h) M act (SUC n))
               (group_shapiro_map G h M act (SUC n))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `module r (M:B group#(A->B->B))` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`]
      GROUP_DIMENSION_SHIFT_SHORT_EXACT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o CONJUNCT1 o CONJUNCT2)) THEN
    MAP_EVERY ABBREV_TAC
     [`E = group_coinduced (subgroup_generated G h)
            {group_id (subgroup_generated G h)} (M:B group#(A->B->B))
            (\g:K x:B. x)`;
      `u = group_coinduced_embedding (subgroup_generated G h)
            (act:K->B->B)`] THEN
    SUBGOAL_THEN
     `module_isomorphism r
       (group_cohomology (subgroup_generated G h) (Q:C group#(A->C->C))
                         actq n,
        group_cohomology (subgroup_generated G h) (M:B group#(A->B->B)) act
                         (SUC n))
       (group_connecting_map (subgroup_generated G h)
         (M,E:(K->B) group#(A->(K->B)->(K->B)))
         (act,group_coinduced_action (subgroup_generated G h))
         (u:B->K->B,v:(K->B)->C) n)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_ISOMORPHISM_GROUP_CONNECTING_MAP THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "E" THEN CONJ_TAC THEN
      MATCH_MP_TAC TRIVIAL_GROUP_COHOMOLOGY_COINDUCED THEN
      ASM_REWRITE_TAC[NOT_SUC] THEN
      FIRST_ASSUM(MATCH_ACCEPT_TAC o
        MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_module r G (group_coinduced G h (M:B group#(A->B->B)) act)
                       (group_coinduced_action G) /\
      group_module r G
       (group_coinduced G h (E:(K->B) group#(A->(K->B)->(K->B)))
          (group_coinduced_action (subgroup_generated G h)))
       (group_coinduced_action G) /\
      group_module r G (group_coinduced G h (Q:C group#(A->C->C)) actq)
       (group_coinduced_action G)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MODULE_COINDUCED]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
      `act:K->B->B`; `E:(K->B) group#(A->(K->B)->(K->B))`;
      `group_coinduced_action (subgroup_generated G (h:K->bool)):
         K->(K->B)->(K->B)`;
      `Q:C group#(A->C->C)`; `actq:K->C->C`; `u:B->K->B`;
      `v:(K->B)->C`] GROUP_COINDUCED_SHORT_EXACT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `h:K->bool`; `M:B group#(A->B->B)`;
      `act:K->B->B`; `E:(K->B) group#(A->(K->B)->(K->B))`;
      `group_coinduced_action (subgroup_generated G (h:K->bool)):
         K->(K->B)->(K->B)`; `u:B->K->B`]
      GROUP_MODULE_HOMOMORPHISM_COINDUCED) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `h:K->bool`;
      `E:(K->B) group#(A->(K->B)->(K->B))`;
      `group_coinduced_action (subgroup_generated G (h:K->bool)):
         K->(K->B)->(K->B)`;
      `Q:C group#(A->C->C)`; `actq:K->C->C`; `v:(K->B)->C`]
      GROUP_MODULE_HOMOMORPHISM_COINDUCED) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `!k. ~(k = 0)
          ==> trivial_group(FST(group_cohomology G
                (group_coinduced G h (E:(K->B) group#(A->(K->B)->(K->B)))
                   (group_coinduced_action (subgroup_generated G h)))
                (group_coinduced_action G) k))`
    ASSUME_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`;
                     `M:B group#(A->B->B)`; `act:K->B->B`; `k:num`]
        TRIVIAL_GROUP_COHOMOLOGY_COINDUCED_COINDUCED) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`;
      `group_coinduced (G:K group) h (M:B group#(A->B->B)) act`;
      `group_coinduced_action G:K->(K->B)->(K->B)`;
      `group_coinduced (G:K group) h (E:(K->B) group#(A->(K->B)->(K->B)))
         (group_coinduced_action (subgroup_generated G h))`;
      `group_coinduced_action G:K->(K->K->B)->(K->K->B)`;
      `group_coinduced (G:K group) h (Q:C group#(A->C->C)) actq`;
      `group_coinduced_action G:K->(K->C)->(K->C)`;
      `\f. RESTRICTION (group_carrier G) (\x:K. (u:B->K->B)(f x))`;
      `\f. RESTRICTION (group_carrier G) (\x:K. (v:(K->B)->C)(f x))`;
      `n:num`] MODULE_ISOMORPHISM_GROUP_CONNECTING_MAP) THEN
    ASM_SIMP_TAC[NOT_SUC] THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`r:A ring`;
      `group_cohomology (G:K group)
        (group_coinduced G h (M:B group#(A->B->B)) act)
        (group_coinduced_action G) (SUC n)`;
      `group_cohomology (subgroup_generated (G:K group) h)
        (M:B group#(A->B->B)) act (SUC n)`;
      `group_cohomology (G:K group)
        (group_coinduced G h (Q:C group#(A->C->C)) actq)
        (group_coinduced_action G) n`;
      `group_shapiro_map (G:K group) h (M:B group#(A->B->B)) act (SUC n)`;
      `group_connecting_map (G:K group)
       (group_coinduced G h (M:B group#(A->B->B)) act,
        group_coinduced G h (E:(K->B) group#(A->(K->B)->(K->B)))
          (group_coinduced_action (subgroup_generated G h)))
       (group_coinduced_action G,group_coinduced_action G)
       ((\f. RESTRICTION (group_carrier G) (\x:K. (u:B->K->B)(f x))),
        (\f. RESTRICTION (group_carrier G) (\x:K. (v:(K->B)->C)(f x))))
       n`;
      `group_connecting_map (subgroup_generated (G:K group) h)
       (M:B group#(A->B->B),E:(K->B) group#(A->(K->B)->(K->B)))
       (act:K->B->B,group_coinduced_action (subgroup_generated G h))
       (u:B->K->B,v:(K->B)->C) n o
      group_shapiro_map G h (Q:C group#(A->C->C)) actq n`]
     MODULE_ISOMORPHISM_CANCEL_RIGHT) THEN
    ASM_SIMP_TAC[MODULE_GROUP_COHOMOLOGY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `group_cohomology (subgroup_generated (G:K group) h)
         (Q:C group#(A->C->C)) actq n` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `z:((num->K)->K->C)->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM; group_shapiro_map] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NATURALITY_GROUP_CONNECTING_MAP THEN
    EXISTS_TAC `r:A ring` THEN
    EXISTS_TAC `group_coinduced (G:K group) h (Q:C group#(A->C->C)) actq` THEN
    EXISTS_TAC `group_coinduced_action G:K->(K->C)->(K->C)` THEN
    EXISTS_TAC `\f:K->K->B. f(group_id G)` THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_INCLUSION] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`]
      MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `E:(K->B) group#(A->(K->B)->(K->B))`;
                   `group_coinduced_action (subgroup_generated G (h:K->bool)):
                      K->(K->B)->(K->B)`; `h:K->bool`]
      MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `Q:C group#(A->C->C)`;
                   `actq:K->C->C`; `h:K->bool`]
      MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; RESTRICTION;
                 GROUP_ID]) in
  let lemma = prove
   (`!r G h (M:X group#(A->X->X)) (act:K->X->X) n (i:(K->X)->Y).
          h subgroup_of G /\ group_module r (subgroup_generated G h) M act /\
          ~(n = 0) /\ (!x y. i x = i y ==> x = y) /\
          (!(Q:Y group#(A->Y->Y)) actq.
              group_module r (subgroup_generated G h) Q actq
              ==> module_isomorphism r
                   (group_cohomology G (group_coinduced G h Q actq)
                                       (group_coinduced_action G) n,
                    group_cohomology (subgroup_generated G h) Q actq n)
                   (group_shapiro_map G h Q actq n))
          ==> module_isomorphism r
               (group_cohomology G (group_coinduced G h M act)
                                   (group_coinduced_action G) (SUC n),
                group_cohomology (subgroup_generated G h) M act (SUC n))
               (group_shapiro_map G h M act (SUC n))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                   `M:X group#(A->X->X)`; `act:K->X->X`]
      GROUP_DIMENSION_SHIFT) THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                   `M:X group#(A->X->X)`; `act:K->X->X`]
      GROUP_DIMENSION_SHIFT_SHORT_EXACT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    MAP_EVERY ABBREV_TAC
     [`E = group_coinduced (subgroup_generated G h)
            {group_id (subgroup_generated G h)} (M:X group#(A->X->X))
            (\g:K x:X. x)`;
      `M1 = group_dimension_shift (subgroup_generated G h)
             (M:X group#(A->X->X)) (act:K->X->X)`;
      `a1 = group_dimension_shift_action (subgroup_generated G h)
             (M:X group#(A->X->X)) (act:K->X->X)`;
      `u = group_coinduced_embedding (subgroup_generated G h) (act:K->X->X)`;
      `v = group_dimension_shift_projection (subgroup_generated G h)
            (M:X group#(A->X->X)) (act:K->X->X)`] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `subgroup_generated G (h:K->bool)`;
      `M1:((K->X)->bool) group#(A->((K->X)->bool)->((K->X)->bool))`;
      `a1:K->((K->X)->bool)->((K->X)->bool)`;
      `\X. (i:(K->X)->Y)
            (@f. f IN group_carrier(FST(E:(K->X) group#(A->(K->X)->(K->X)))) /\
                 (v:(K->X)->((K->X)->bool)) f = X)`]
     GROUP_MODULE_ISOMORPHIC_COPY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `!z. z IN group_carrier(FST(M1:((K->X)->bool) group#
                                      (A->((K->X)->bool)->((K->X)->bool))))
            ==> ?f. f IN group_carrier
                          (FST(E:(K->X) group#(A->(K->X)->(K->X)))) /\
                    (v:(K->X)->((K->X)->bool)) f = z`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o check (fun th ->
          head "short_exact_module_sequence" (concl th))) THEN
        REWRITE_TAC[short_exact_module_sequence; MODULE_EPIMORPHISM;
                    group_image;
                    group_epimorphism] THEN
        REWRITE_TAC[EXTENSION; IN_IMAGE] THEN MESON_TAC[];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`x:(K->X)->bool`; `y:(K->X)->bool`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPEC
       `\f. f IN group_carrier(FST(E:(K->X) group#(A->(K->X)->(K->X)))) /\
            (v:(K->X)->((K->X)->bool)) f = x` SELECT_AX) THEN
      MP_TAC(ISPEC
       `\f. f IN group_carrier(FST(E:(K->X) group#(A->(K->X)->(K->X)))) /\
            (v:(K->X)->((K->X)->bool)) f = y` SELECT_AX) THEN
      REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`Q:Y group#(A->Y->Y)`; `actq:K->Y->Y`] THEN
    ABBREV_TAC
     `w = \X. (i:(K->X)->Y)
           (@f. f IN group_carrier(FST(E:(K->X) group#(A->(K->X)->(K->X)))) /\
                (v:(K->X)->((K->X)->bool)) f = X)` THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:Y`,`:C`] shift) THEN
    MAP_EVERY EXISTS_TAC
     [`Q:Y group#(A->Y->Y)`; `actq:K->Y->Y`;
      `(w:((K->X)->bool)->Y) o (v:(K->X)->((K->X)->bool))`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `M1:((K->X)->bool) group#(A->((K->X)->bool)->((K->X)->bool))` THEN
      EXISTS_TAC `a1:K->((K->X)->bool)->((K->X)->bool)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o
      check (fun th -> head "module_isomorphism" (concl th) &&
                       rand(concl th) = `w:((K->X)->bool)->Y`)) THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM th) THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[GROUP_ISOMORPHISM]
        (MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM th))) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      head "short_exact_module_sequence" (concl th))) THEN
    REWRITE_TAC[short_exact_module_sequence; module_exactness;
                MODULE_EPIMORPHISM_SURJECTIVE] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[IMAGE_o] THEN
    MATCH_MP_TAC(TAUT `p /\ q ==> (p /\ q) /\ p`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `M1:((K->X)->bool) group#(A->((K->X)->bool)->((K->X)->bool))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `x:K->X` THEN ASM_CASES_TAC
     `(x:K->X) IN group_carrier(FST(E:(K->X) group#(A->(K->X)->(K->X))))` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(v:(K->X)->((K->X)->bool)) x IN
      group_carrier(FST(M1:((K->X)->bool) group#
                           (A->((K->X)->bool)->((K->X)->bool))))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `group_homomorphism
       (FST(M1:((K->X)->bool) group#(A->((K->X)->bool)->((K->X)->bool))),
        FST(Q:Y group#(A->Y->Y))) (w:((K->X)->bool)->Y)` THEN
    REWRITE_TAC[group_homomorphism] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
    EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[GROUP_ID]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n (Q:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))) actq.
        group_module r (subgroup_generated (G:K group) h) Q actq
        ==> module_isomorphism r
             (group_cohomology G (group_coinduced G h Q actq)
                                 (group_coinduced_action G) n,
              group_cohomology (subgroup_generated G h) Q actq n)
             (group_shapiro_map G h Q actq n)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC low THEN
      ASM_REWRITE_TAC[LE_0];
      ALL_TAC] THEN
    ASM_CASES_TAC `n = 0` THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC low THEN ASM_REWRITE_TAC[ARITH];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:(num->K)->B`,`:Y`] lemma) THEN
    EXISTS_TAC `\f:K->(num->K)->B. \s:num->K. f (s 0) (\k. s(SUC k))` THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x:K->(num->K)->B`; `y:K->(num->K)->B`] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`a:K`; `t:num->K`] THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `\k. if k = 0 then a else (t:num->K)(k - 1)`) THEN
    REWRITE_TAC[NOT_SUC; SUC_SUB1; ETA_AX];
    ALL_TAC] THEN
  ASM_CASES_TAC `n <= 1` THEN ASM_SIMP_TAC[low] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
   (SPEC `n:num` num_CASES) THENL [ASM_MESON_TAC[LE_0]; ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:(num->K)->B`,`:Y`] lemma) THEN
  EXISTS_TAC `\f:K->B. \s:num->K. f (s 0)` THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K->B`; `y:K->B`] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN DISCH_TAC THEN X_GEN_TAC `a:K` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\k:num. (a:K)`) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Shapiro's lemma for the invariants of a normal subgroup, the form that    *)
(* passes to the quotients of G by its normal subgroups (as for a profinite  *)
(* group and its open normal subgroups). Let h be a subgroup of G and M an   *)
(* h-module, and write Coind M for group_coinduced G h M act. For a normal   *)
(* subgroup V of h, evaluation at the identity takes the V-invariants of     *)
(* Coind M to the V-invariants of M, compatibly with the actions of h/V. If  *)
(* V is normal in G, the V-invariants of Coind M are isomorphic as a module  *)
(* for G/V to the module co-induced from h/V to G/V of M^V, by               *)
(* f |-> (X |-> f(@x. x IN X)); so by Shapiro's lemma the map of the         *)
(* compatible pair of the inclusion of h/V in G/V and the evaluation is an   *)
(* isomorphism from H^n(G/V,(Coind M)^V) onto H^n(h/V,M^V) in every degree.  *)
(* These isomorphisms commute with the transition maps for V inside U.       *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_COINDUCED_INVARIANTS_EVAL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h V.
        h subgroup_of G /\ V normal_subgroup_of subgroup_generated G h /\
        group_module r (subgroup_generated G h) M act
        ==> module_homomorphism r
             (module_on (group_coinduced G h M act)
                (group_invariants (subgroup_generated G V)
                   (group_coinduced G h M act) (group_coinduced_action G)),
              module_on M (group_invariants (subgroup_generated G V) M act))
             (\f. f(group_id G)) /\
            (!X f. X IN group_carrier
                         (quotient_group (subgroup_generated G h) V) /\
                   f IN group_invariants (subgroup_generated G V)
                          (group_coinduced G h M act)
                          (group_coinduced_action G)
                   ==> group_quotient_action (group_coinduced_action G) X f
                         (group_id G) =
                       group_quotient_action act X (f(group_id G)))`,
  PURE_REWRITE_TAC[module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`]
    MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f. f IN group_invariants (subgroup_generated G (V:K->bool))
               (group_coinduced G h (M:B group#(A->B->B)) act)
               (group_coinduced_action G)
        ==> f IN group_carrier(FST(group_coinduced G h M act)) /\
            f(group_id G) IN
            group_invariants (subgroup_generated G V) M (act:K->B->B)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[IN_GROUP_INVARIANTS] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o BETA_RULE o
        MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `v:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(v:K) IN h` ASSUME_TAC THENL
       [ASM SET_TAC[]; ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(PURE_REWRITE_RULE[module_on]
      MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(PURE_REWRITE_RULE[module_on]
        MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[FST; SUBSET; FORALL_IN_IMAGE] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `G:K group`;
        `group_coinduced (G:K group) h (M:B group#(A->B->B)) act`;
        `group_coinduced_action G:K->(K->B)->(K->B)`; `V:K->bool`]
       GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
      ASM_SIMP_TAC[GROUP_MODULE_COINDUCED]];
    MAP_EVERY X_GEN_TAC [`X:K->bool`; `f:K->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[group_quotient_action] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`subgroup_generated G (h:K->bool)`; `V:K->bool`;
                   `X:K->bool`] QUOTIENT_GROUP_REPRESENTATIVE) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]]);;

let GROUP_COINDUCED_INVARIANTS_SHAPIRO = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h V n.
        h subgroup_of G /\ V normal_subgroup_of G /\ V SUBSET h /\
        group_module r (subgroup_generated G h) M act
        ==> module_isomorphism r
             (group_cohomology (quotient_group G V)
               (module_on (group_coinduced G h M act)
                  (group_invariants (subgroup_generated G V)
                     (group_coinduced G h M act) (group_coinduced_action G)))
               (group_quotient_action (group_coinduced_action G)) n,
              group_cohomology (quotient_group (subgroup_generated G h) V)
               (module_on M (group_invariants (subgroup_generated G V) M act))
               (group_quotient_action act) n)
             (group_compatible_cohomology_map
               (quotient_group (subgroup_generated G h) V)
               (module_on M (group_invariants (subgroup_generated G V) M act))
               (group_quotient_action act) n (\X. X) (\f. f(group_id G)))`,
  let head s tm =
    try fst(dest_const(fst(strip_comb tm))) = s with Failure _ -> false in
  PURE_REWRITE_TAC[module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
    lhand(concl th) = `h:K->bool`)) THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `V:K->bool`]
    QUOTIENT_GROUP_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(V:K->bool) normal_subgroup_of subgroup_generated G h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{right_coset G V x | x IN h} subgroup_of quotient_group G (V:K->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:K group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`] GROUP_MODULE_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `group_coinduced (G:K group) h (M:B group#(A->B->B)) act`;
                 `group_coinduced_action G:K->(K->B)->(K->B)`; `V:K->bool`]
    (PURE_REWRITE_RULE[module_on] GROUP_MODULE_QUOTIENT_GROUP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `group_coinduced (G:K group) h (M:B group#(A->B->B)) act`;
                 `group_coinduced_action G:K->(K->B)->(K->B)`; `V:K->bool`]
    GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `V:K->bool`]
    QUOTIENT_GROUP_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `V:K->bool`]
    (PURE_REWRITE_RULE[module_on] GROUP_MODULE_QUOTIENT_GROUP)) THEN
  ASM_REWRITE_TAC[MATCH_MP SUBGROUP_GENERATED_IDEMPOT
    (ASSUME `(V:K->bool) SUBSET h`)] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `V:K->bool`]
    GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP SUBGROUP_GENERATED_IDEMPOT
    (ASSUME `(V:K->bool) SUBSET h`)] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group G (V:K->bool)`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G (V:K->bool)) M
          (act:K->B->B)),SND M)`;
    `group_quotient_action (act:K->B->B)`;
    `{right_coset G V x | x IN h}:(K->bool)->bool`]
   GROUP_MODULE_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group G (V:K->bool)`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G (V:K->bool)) M
          (act:K->B->B)),SND M)`;
    `group_quotient_action (act:K->B->B)`;
    `{right_coset G V x | x IN h}:(K->bool)->bool`; `n:num`]
   GROUP_SHAPIRO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y m. y IN h /\
          m IN group_invariants (subgroup_generated G V)
                 (M:B group#(A->B->B)) act
          ==> group_quotient_action act (right_coset G (V:K->bool) y) m =
              (act:K->B->B) y m`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `V:K->bool`;
                   `y:K`; `m:B`] GROUP_QUOTIENT_ACTION) THEN
    ASM_SIMP_TAC[RIGHT_COSET_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 MATCH_MP SUBGROUP_GENERATED_IDEMPOT
                   (ASSUME `(V:K->bool) SUBSET h`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_invariants (subgroup_generated G (V:K->bool))
               (group_coinduced G h (M:B group#(A->B->B)) act)
               (group_coinduced_action G)
        ==> (!x. ~(x IN group_carrier G) ==> (f:K->B) x = ARB) /\
            (!y x. y IN h /\ x IN group_carrier G
                   ==> f(group_mul G y x) = act y (f x)) /\
            (!v x. v IN V /\ x IN group_carrier G
                   ==> f(group_mul G v x) = f x /\ f(group_mul G x v) = f x) /\
            (!x. x IN group_carrier G
                 ==> f x IN group_invariants (subgroup_generated G V) M act)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:K->B` THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `group_coinduced (G:K group) h (M:B group#(A->B->B)) act`;
                   `group_coinduced_action G:K->(K->B)->(K->B)`; `V:K->bool`]
      GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE[EXTENSION; IN_ELIM_THM]
      (CONJUNCT2 th)]) THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `V:K->bool`]
      GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
    REWRITE_TAC[MATCH_MP SUBGROUP_GENERATED_IDEMPOT
      (ASSUME `(V:K->bool) SUBSET h`)] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE[EXTENSION; IN_ELIM_THM]
      (CONJUNCT2 th)]) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`] GROUP_COINDUCED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE[EXTENSION; IN_ELIM_THM]
      (CONJUNCT1(CONJUNCT2 th))]) THEN
    REWRITE_TAC[group_coinduced_action; cartesian_product; IN_ELIM_THM;
                EXTENSIONAL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!v x. v IN V /\ x IN group_carrier G
                        ==> (f:K->B)(group_mul G x v) = f x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `x:K` o C MP (ASSUME `(v:K) IN V`) o
        SPEC `v:K`) THEN
      ASM_REWRITE_TAC[RESTRICTION];
      ALL_TAC] THEN
    SUBGOAL_THEN `!v x. v IN V /\ x IN group_carrier G
                        ==> (f:K->B)(group_mul G v x) = f x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(v:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul G (v:K) x =
        group_mul G x (group_mul G (group_inv G x) (group_mul G v x))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[IN_NORMAL_SUBGROUP_CONJUGATE_INV]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    X_GEN_TAC `v:K` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `(f:K->B)(group_mul G v x)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f y z. f IN group_invariants (subgroup_generated G (V:K->bool))
                   (group_coinduced G h (M:B group#(A->B->B)) act)
                   (group_coinduced_action G) /\
            z IN group_carrier G /\ y IN right_coset G V z
            ==> (f:K->B) y = f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `(y:K) IN right_coset G V z` THEN
    REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:K` (X_CHOOSE_THEN `w:K`
      STRIP_ASSUME_TAC)) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism r (quotient_group G (V:K->bool))
     ((subgroup_generated (FST(group_coinduced G h (M:B group#(A->B->B)) act))
        (group_invariants (subgroup_generated G V)
           (group_coinduced G h M act) (group_coinduced_action G)),
       SND(group_coinduced G h M act)),
      group_coinduced (quotient_group G V) {right_coset G V x | x IN h}
       (subgroup_generated (FST M)
          (group_invariants (subgroup_generated G V) M act),SND M)
       (group_quotient_action act))
     (group_quotient_action (group_coinduced_action G),
      group_coinduced_action (quotient_group G V))
     (\f:K->B. RESTRICTION (group_carrier(quotient_group G V))
                 (\X. f(@x. x IN X)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`] GROUP_COINDUCED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `quotient_group G (V:K->bool)`;
      `(subgroup_generated (FST(M:B group#(A->B->B)))
         (group_invariants (subgroup_generated G (V:K->bool)) M
            (act:K->B->B)),SND M)`;
      `group_quotient_action (act:K->B->B)`;
      `{right_coset G V x | x IN h}:(K->bool)->bool`]
     GROUP_COINDUCED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
      (ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM] o GEN_REWRITE_RULE I [EXTENSION])
      STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[group_module_homomorphism; module_homomorphism;
                GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; FST; SND] THEN
    SUBGOAL_THEN
     `!X. X IN group_carrier(quotient_group G V)
          ==> (@x:K. x IN X) IN group_carrier G /\ (@x. x IN X) IN X /\
              right_coset G V (@x. x IN X) = X`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[QUOTIENT_GROUP_REPRESENTATIVE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:K. x IN group_carrier G
            ==> right_coset G V x IN group_carrier(quotient_group G V)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `f:K->B` THEN
      DISCH_TAC THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`Y:K->bool`; `X:K->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:K` STRIP_ASSUME_TAC)
        ASSUME_TAC) THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `x:K = @x. x IN X` THEN
      SUBGOAL_THEN `(x:K) IN group_carrier G /\ right_coset G V x = X`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP_MUL; RESTRICTION; GROUP_MUL] THEN
      SUBGOAL_THEN `group_mul (G:K group) y x IN group_carrier G /\
                    right_coset G (V:K->bool) (group_mul G y x) IN
                    group_carrier(quotient_group G V)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(f:K->B)(group_mul G y x)` THEN CONJ_TAC THENL
       [FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME
            `right_coset (G:K group) V (group_mul G y x) IN
             group_carrier(quotient_group G V)`) o
            SPEC `right_coset (G:K group) V (group_mul G y x)` o
            check (fun th -> is_forall(concl th) &&
                             can (find_term is_select) (concl th))) THEN
          FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION];
      REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION];
      MAP_EVERY X_GEN_TAC [`g:K->bool`; `f:K->B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      REWRITE_TAC[group_quotient_action; group_coinduced_action;
                  RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
      ABBREV_TAC `g0:K = @y. y IN g` THEN ABBREV_TAC `x1:K = @x. x IN X` THEN
      SUBGOAL_THEN
       `(g0:K) IN group_carrier G /\ right_coset G V g0 = g /\
        (x1:K) IN group_carrier G /\ right_coset G V x1 = X`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_var(rhs(concl th)) &&
        (rhs(concl th) = `g:K->bool` || rhs(concl th) = `X:K->bool`)))) THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP_MUL; RESTRICTION; GROUP_MUL] THEN
      SUBGOAL_THEN `group_mul (G:K group) x1 g0 IN group_carrier G /\
                    right_coset G (V:K->bool) (group_mul G x1 g0) IN
                    group_carrier(quotient_group G V)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME
        `right_coset (G:K group) V (group_mul G x1 g0) IN
         group_carrier(quotient_group G V)`) o
        SPEC `right_coset (G:K group) V (group_mul G x1 g0)` o
        check (fun th -> is_forall(concl th) &&
                         can (find_term is_select) (concl th))) THEN
      CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism r (quotient_group G (V:K->bool))
     (group_coinduced (quotient_group G V) {right_coset G V x | x IN h}
       (subgroup_generated (FST(M:B group#(A->B->B)))
          (group_invariants (subgroup_generated G V) M act),SND M)
       (group_quotient_action act),
      (subgroup_generated (FST(group_coinduced G h M act))
        (group_invariants (subgroup_generated G V)
           (group_coinduced G h M act) (group_coinduced_action G)),
       SND(group_coinduced G h M act)))
     (group_coinduced_action (quotient_group G V),
      group_quotient_action (group_coinduced_action G))
     (\u:(K->bool)->B. RESTRICTION (group_carrier G)
                         (\x. u(right_coset G V x)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`] GROUP_COINDUCED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
      (ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM] o GEN_REWRITE_RULE I [EXTENSION])
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `quotient_group G (V:K->bool)`;
      `(subgroup_generated (FST(M:B group#(A->B->B)))
         (group_invariants (subgroup_generated G (V:K->bool)) M
            (act:K->B->B)),SND M)`;
      `group_quotient_action (act:K->B->B)`;
      `{right_coset G V x | x IN h}:(K->bool)->bool`]
     GROUP_COINDUCED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
      (ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM] o GEN_REWRITE_RULE I [EXTENSION])
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                   `group_coinduced (G:K group) h (M:B group#(A->B->B)) act`;
                   `group_coinduced_action G:K->(K->B)->(K->B)`; `V:K->bool`]
      GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM] o
      GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT2) THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `V:K->bool`]
      GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
    REWRITE_TAC[MATCH_MP SUBGROUP_GENERATED_IDEMPOT
      (ASSUME `(V:K->bool) SUBSET h`)] THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM] o
      GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT2) THEN
    SUBGOAL_THEN
     `!x:K. x IN group_carrier G
            ==> right_coset G V x IN group_carrier(quotient_group G V)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_module_homomorphism; module_homomorphism;
                GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; FST; SND] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `u:(K->bool)->B` THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      STRIP_TAC THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
        ASM_SMT_TAC[];
        MAP_EVERY X_GEN_TAC [`y:K`; `x:K`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GSYM QUOTIENT_GROUP_MUL] THEN
        ASM_SMT_TAC[];
        X_GEN_TAC `v:K` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(v:K) IN group_carrier G` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[group_coinduced_action; RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `x:K` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN AP_TERM_TAC THEN
        ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; group_div] THEN
        MP_TAC(ISPECL [`G:K group`; `V:K->bool`; `x:K`; `v:K`]
          IN_NORMAL_SUBGROUP_CONJUGATION) THEN
        ASM_SIMP_TAC[group_conjugation; GROUP_INV; GROUP_MUL_ASSOC]];
      REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION];
      REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION];
      MAP_EVERY X_GEN_TAC [`g:K->bool`; `u:(K->bool)->B`] THEN STRIP_TAC THEN
      REWRITE_TAC[group_quotient_action; group_coinduced_action;
                  RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      ABBREV_TAC `g0:K = @y. y IN g` THEN
      SUBGOAL_THEN `(g0:K) IN group_carrier G /\ right_coset G V g0 = g`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[QUOTIENT_GROUP_REPRESENTATIVE]; ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `g:K->bool`)) THEN
      ASM_SIMP_TAC[RESTRICTION; QUOTIENT_GROUP_MUL; GROUP_MUL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group G (V:K->bool)`;
    `(subgroup_generated (FST(group_coinduced G h (M:B group#(A->B->B)) act))
       (group_invariants (subgroup_generated G (V:K->bool))
          (group_coinduced G h M act) (group_coinduced_action G)),
      SND(group_coinduced G h M act))`;
    `group_quotient_action (group_coinduced_action G:K->(K->B)->(K->B))`;
    `group_coinduced (quotient_group G V) {right_coset G V x | x IN h}
       (subgroup_generated (FST(M:B group#(A->B->B)))
          (group_invariants (subgroup_generated G (V:K->bool)) M act),SND M)
       (group_quotient_action act)`;
    `group_coinduced_action (quotient_group G (V:K->bool)):
       (K->bool)->((K->bool)->B)->((K->bool)->B)`;
    `\f:K->B. RESTRICTION (group_carrier(quotient_group G V))
                (\X. f(@x. x IN X))`;
    `\u:(K->bool)->B. RESTRICTION (group_carrier G)
                        (\x. u(right_coset G (V:K->bool) x))`;
    `n:num`] MODULE_ISOMORPHISMS_GROUP_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `f:K->B` THEN
      DISCH_TAC THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:K` THEN
      REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `right_coset G V (x:K) IN group_carrier(quotient_group G V)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`G:K group`; `V:K->bool`; `right_coset G V (x:K)`]
        QUOTIENT_GROUP_REPRESENTATIVE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `u:(K->bool)->B` THEN
      MP_TAC(ISPECL
       [`r:A ring`; `quotient_group G (V:K->bool)`;
        `(subgroup_generated (FST(M:B group#(A->B->B)))
           (group_invariants (subgroup_generated G (V:K->bool)) M
              (act:K->B->B)),SND M)`;
        `group_quotient_action (act:K->B->B)`;
        `{right_coset G V x | x IN h}:(K->bool)->bool`]
       GROUP_COINDUCED) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE[IN_ELIM_THM]
        (GEN_REWRITE_RULE I [EXTENSION] (CONJUNCT1(CONJUNCT2 th)))]) THEN
      REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL] THEN
      STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
      X_GEN_TAC `X:K->bool` THEN REWRITE_TAC[RESTRICTION] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`G:K group`; `V:K->bool`; `X:K->bool`]
        QUOTIENT_GROUP_REPRESENTATIVE) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_ISOMORPHISMS_IMP_ISOMORPHISM)] THEN
  MATCH_MP_TAC(MODULE_VAR_RULE MODULE_ISOMORPHISM_EQ) THEN
  EXISTS_TAC
   `group_shapiro_map (quotient_group G (V:K->bool))
      {right_coset G V x | x IN h}
      (subgroup_generated (FST(M:B group#(A->B->B)))
         (group_invariants (subgroup_generated G V) M act),SND M)
      (group_quotient_action (act:K->B->B)) n o
    group_cohomology_map (quotient_group G V)
      (group_coinduced (quotient_group G V) {right_coset G V x | x IN h}
         (subgroup_generated (FST M)
            (group_invariants (subgroup_generated G V) M act),SND M)
         (group_quotient_action act))
      (group_coinduced_action (quotient_group G V)) n
      (\f:K->B. RESTRICTION (group_carrier(quotient_group G V))
                  (\X. f(@x. x IN X)))` THEN
  ASM_SIMP_TAC[MODULE_GROUP_COHOMOLOGY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `group_cohomology (quotient_group G (V:K->bool))
      (group_coinduced (quotient_group G V) {right_coset G V x | x IN h}
         (subgroup_generated (FST(M:B group#(A->B->B)))
            (group_invariants (subgroup_generated G V) M act),SND M)
         (group_quotient_action (act:K->B->B)))
      (group_coinduced_action (quotient_group G V)) n` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:((num->K->bool)->K->B)->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM; group_shapiro_map;
              GROUP_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group G (V:K->bool)`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G (V:K->bool)) M
          (act:K->B->B)),SND M)`;
    `group_quotient_action (act:K->B->B)`;
    `{right_coset G V x | x IN h}:(K->bool)->bool`]
   MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [group_module_homomorphism] o check (fun th ->
      can (find_term is_select) (concl th) &&
      head "group_module_homomorphism" (concl th))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group G (V:K->bool)`;
    `(subgroup_generated (FST(group_coinduced G h (M:B group#(A->B->B)) act))
       (group_invariants (subgroup_generated G (V:K->bool))
          (group_coinduced G h M act) (group_coinduced_action G)),
      SND(group_coinduced G h M act))`;
    `group_quotient_action (group_coinduced_action G:K->(K->B)->(K->B))`;
    `quotient_group G (V:K->bool)`;
    `group_coinduced (quotient_group G V) {right_coset G V x | x IN h}
       (subgroup_generated (FST(M:B group#(A->B->B)))
          (group_invariants (subgroup_generated G (V:K->bool)) M act),SND M)
       (group_quotient_action act)`;
    `group_coinduced_action (quotient_group G (V:K->bool)):
       (K->bool)->((K->bool)->B)->((K->bool)->B)`;
    `subgroup_generated (quotient_group G (V:K->bool))
       {right_coset G V x | x IN h}`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G (V:K->bool)) M
          (act:K->B->B)),SND M)`;
    `group_quotient_action (act:K->B->B)`;
    `\x:K->bool. x`;
    `\f:K->B. RESTRICTION (group_carrier(quotient_group G V))
                (\X. f(@x. x IN X))`;
    `\x:K->bool. x`;
    `\f:(K->bool)->B. f(group_id(quotient_group G (V:K->bool)))`;
    `n:num`; `z:((num->K->bool)->K->B)->bool`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; GROUP_HOMOMORPHISM_INCLUSION] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o BETA_RULE o check (fun th ->
        is_forall(concl th) && can (find_term is_select) (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) =
                                     "group_quotient_action"
                                 with Failure _ -> false)) (concl th))) THEN
      ASM_REWRITE_TAC[FST];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `quotient_group G (V:K->bool)`;
    `(subgroup_generated (FST(group_coinduced G h (M:B group#(A->B->B)) act))
       (group_invariants (subgroup_generated G (V:K->bool))
          (group_coinduced G h M act) (group_coinduced_action G)),
      SND(group_coinduced G h M act))`;
    `group_quotient_action (group_coinduced_action G:K->(K->B)->(K->B))`] THEN
  ASM_REWRITE_TAC[o_THM] THEN
  REWRITE_TAC[o_DEF; GROUP_HOMOMORPHISM_INCLUSION] THEN
  X_GEN_TAC `y:K->B` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_ID; RESTRICTION] THEN
  SUBGOAL_THEN `(V:K->bool) IN group_carrier(quotient_group G V)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `quotient_group G (V:K->bool)` GROUP_ID) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:K group`; `V:K->bool`; `V:K->bool`]
    QUOTIENT_GROUP_REPRESENTATIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_ID; RIGHT_COSET_ID; SUBGROUP_OF_IMP_SUBSET]);;

let GROUP_COINDUCED_INVARIANTS_TRANSITION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h U V n z.
        h subgroup_of G /\ U normal_subgroup_of G /\ V normal_subgroup_of G /\
        V SUBSET U /\ U SUBSET h /\
        group_module r (subgroup_generated G h) M act /\
        z IN group_carrier(FST(group_cohomology (quotient_group G U)
               (module_on (group_coinduced G h M act)
                  (group_invariants (subgroup_generated G U)
                     (group_coinduced G h M act) (group_coinduced_action G)))
               (group_quotient_action (group_coinduced_action G)) n))
        ==> group_compatible_cohomology_map
              (quotient_group (subgroup_generated G h) V)
              (module_on M (group_invariants (subgroup_generated G V) M act))
              (group_quotient_action act) n (\X. X) (\f. f(group_id G))
              (group_inflation_transition G U V (group_coinduced G h M act)
                 (group_coinduced_action G) n z) =
            group_inflation_transition (subgroup_generated G h) U V M act n
              (group_compatible_cohomology_map
                 (quotient_group (subgroup_generated G h) U)
                 (module_on M
                   (group_invariants (subgroup_generated G U) M act))
                 (group_quotient_action act) n (\X. X) (\f. f(group_id G))
                 z)`,
  PURE_REWRITE_TAC[module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(V:K->bool) SUBSET h` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(U:K->bool) normal_subgroup_of subgroup_generated G h /\
                (V:K->bool) normal_subgroup_of subgroup_generated G h`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`] GROUP_MODULE_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `U:K->bool`]
    (PURE_REWRITE_RULE[module_on]
      MODULE_HOMOMORPHISM_COINDUCED_INVARIANTS_EVAL)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `V:K->bool`]
    (PURE_REWRITE_RULE[module_on]
      MODULE_HOMOMORPHISM_COINDUCED_INVARIANTS_EVAL)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `group_coinduced (G:K group) h (M:B group#(A->B->B)) act`;
                 `group_coinduced_action G:K->(K->B)->(K->B)`;
                 `U:K->bool`; `V:K->bool`]
    (PURE_REWRITE_RULE[module_on] GROUP_QUOTIENT_TRANSITION_COMPATIBLE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `U:K->bool`; `V:K->bool`]
    (PURE_REWRITE_RULE[module_on] GROUP_QUOTIENT_TRANSITION_COMPATIBLE)) THEN
  ASM_REWRITE_TAC[MATCH_MP SUBGROUP_GENERATED_IDEMPOT
                    (ASSUME `(V:K->bool) SUBSET h`);
                  MATCH_MP SUBGROUP_GENERATED_IDEMPOT
                    (ASSUME `(U:K->bool) SUBSET h`)] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `group_coinduced (G:K group) h (M:B group#(A->B->B)) act`;
                 `group_coinduced_action G:K->(K->B)->(K->B)`; `U:K->bool`]
    GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `group_coinduced (G:K group) h (M:B group#(A->B->B)) act`;
                 `group_coinduced_action G:K->(K->B)->(K->B)`; `V:K->bool`]
    GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_homomorphism (quotient_group (subgroup_generated G h) U,
                        quotient_group G (U:K->bool)) (\X:K->bool. X) /\
    group_homomorphism (quotient_group (subgroup_generated G h) V,
                        quotient_group G (V:K->bool)) (\X:K->bool. X)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `U:K->bool`]
      QUOTIENT_GROUP_SUBGROUP_GENERATED) THEN
    MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `V:K->bool`]
      QUOTIENT_GROUP_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  REWRITE_TAC[group_inflation_transition; module_on] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group G (U:K->bool)`;
    `(subgroup_generated (FST(group_coinduced G h (M:B group#(A->B->B)) act))
       (group_invariants (subgroup_generated G (U:K->bool))
          (group_coinduced G h M act) (group_coinduced_action G)),
      SND(group_coinduced G h M act))`;
    `group_quotient_action (group_coinduced_action G:K->(K->B)->(K->B))`;
    `quotient_group G (V:K->bool)`;
    `(subgroup_generated (FST(group_coinduced G h (M:B group#(A->B->B)) act))
       (group_invariants (subgroup_generated G (V:K->bool))
          (group_coinduced G h M act) (group_coinduced_action G)),
      SND(group_coinduced G h M act))`;
    `group_quotient_action (group_coinduced_action G:K->(K->B)->(K->B))`;
    `quotient_group (subgroup_generated G h) (V:K->bool)`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G (V:K->bool)) M
          (act:K->B->B)),SND M)`;
    `group_quotient_action (act:K->B->B)`;
    `\X. right_coset G (U:K->bool) (@g:K. g IN X)`; `\x:K->B. x`;
    `\X:K->bool. X`; `\f:K->B. f(group_id G)`;
    `n:num`; `z:((num->K->bool)->K->B)->bool`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FST]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[MATCH_MP SUBGROUP_GENERATED_IDEMPOT
                (ASSUME `(V:K->bool) SUBSET h`)] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group G (U:K->bool)`;
    `(subgroup_generated (FST(group_coinduced G h (M:B group#(A->B->B)) act))
       (group_invariants (subgroup_generated G (U:K->bool))
          (group_coinduced G h M act) (group_coinduced_action G)),
      SND(group_coinduced G h M act))`;
    `group_quotient_action (group_coinduced_action G:K->(K->B)->(K->B))`;
    `quotient_group (subgroup_generated G h) (U:K->bool)`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G (U:K->bool)) M
          (act:K->B->B)),SND M)`;
    `group_quotient_action (act:K->B->B)`;
    `quotient_group (subgroup_generated G h) (V:K->bool)`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated G (V:K->bool)) M
          (act:K->B->B)),SND M)`;
    `group_quotient_action (act:K->B->B)`;
    `\X:K->bool. X`; `\f:K->B. f(group_id G)`;
    `\X. right_coset (subgroup_generated G h) (U:K->bool) (@g:K. g IN X)`;
    `\x:B. x`;
    `n:num`; `z:((num->K->bool)->K->B)->bool`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FST]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[o_DEF; RIGHT_COSET_SUBGROUP_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* Corestriction in all degrees. For a subgroup h of G and a G-module M,     *)
(* restriction to h is the Shapiro map after the map induced by the          *)
(* embedding of M in the module co-induced from h. When h has finite index,  *)
(* the trace is a homomorphism of G-modules from the co-induced module back  *)
(* to M. So in every degree there is an r-linear map cor from H^n(h,M) to    *)
(* H^n(G,M), the map induced by the trace after the inverse of the Shapiro   *)
(* map, with cor o res = [G:h], and restriction is injective when [G:h] is a *)
(* unit of r.                                                                *)
(* ------------------------------------------------------------------------- *)

let GROUP_COHOMOLOGY_RESTRICTION_SHAPIRO = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h n x.
        group_module r G M act /\ h subgroup_of G /\
        x IN group_carrier(FST(group_cohomology G M act n))
        ==> group_shapiro_map G h M act n
              (group_cohomology_map G (group_coinduced G h M act)
                 (group_coinduced_action G) n
                 (group_coinduced_embedding G act) x) =
            group_cohomology_restriction G h M act n x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `h:K->bool` o
    MATCH_MP GROUP_MODULE_SUBGROUP_GENERATED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`]
    GROUP_MODULE_HOMOMORPHISM_GROUP_COINDUCED_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] GROUP_COINDUCED_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`] GROUP_MODULE_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`]
    MODULE_HOMOMORPHISM_COINDUCED_EVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [group_module_homomorphism] o check (fun th ->
      can (find_term (fun t -> try fst(dest_const t) =
        "group_coinduced_embedding" with Failure _ -> false)) (concl th) &&
      not(is_forall(concl th)))) THEN
  REWRITE_TAC[group_shapiro_map; GROUP_COHOMOLOGY_MAP_AS_COMPATIBLE;
              group_cohomology_restriction] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `G:K group`; `group_coinduced (G:K group) h (M:B group#(A->B->B)) act`;
    `group_coinduced_action G:K->(K->B)->(K->B)`;
    `subgroup_generated G (h:K->bool)`; `M:B group#(A->B->B)`;
    `act:K->B->B`; `\x:K. x`; `group_coinduced_embedding G (act:K->B->B)`;
    `\x:K. x`; `\f:K->B. f(group_id G)`; `n:num`;
    `x:((num->K)->B)->bool`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ID; GROUP_HOMOMORPHISM_INCLUSION;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                        `act:K->B->B`] THEN
  ASM_SIMP_TAC[o_THM; GROUP_HOMOMORPHISM_INCLUSION]);;

(* The corestriction in degree n: an r-linear map cor from H^n(h,M) to       *)
(* H^n(G,M) with cor o res = [G:h]. After the Shapiro map it is the map      *)
(* induced by the trace, which sends f to the sum over the left cosets X of  *)
(* h of r(X) f(r(X)^-1), with r(X) = @g. g IN X.                             *)
let GROUP_COHOMOLOGY_CORESTRICTION_RESTRICTION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h n.
        group_module r G M act /\ h subgroup_of G /\
        FINITE(group_cosets G h)
        ==> ?cor. module_homomorphism r
                   (group_cohomology (subgroup_generated G h) M act n,
                    group_cohomology G M act n) cor /\
                  (!x. x IN group_carrier(FST(group_cohomology G M act n))
                      ==> cor(group_cohomology_restriction G h M act n x) =
                          group_pow (FST(group_cohomology G M act n)) x
                           (CARD(group_cosets G h))) /\
                  (!v. v IN group_carrier
                         (FST(group_cohomology G (group_coinduced G h M act)
                                               (group_coinduced_action G) n))
                       ==> cor(group_shapiro_map G h M act n v) =
                           group_cohomology_map G M act n
                            (\f. group_sum (FST M)
                                  {left_coset G g h |g| g IN group_carrier G}
                                  (\X. act (@g. g IN X)
                                          (f(group_inv G (@g. g IN X))))) v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `h:K->bool` o
    MATCH_MP GROUP_MODULE_SUBGROUP_GENERATED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`]
    GROUP_MODULE_HOMOMORPHISM_GROUP_COINDUCED_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] GROUP_COINDUCED_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`] GROUP_MODULE_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`] GROUP_COINDUCED_TRACE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `tr = \f. group_sum (FST(M:B group#(A->B->B)))
              {left_coset G g h |g| g IN group_carrier G}
              (\X. (act:K->B->B) (@g. g IN X)
                     (f(group_inv G (@g. g IN X))))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `n:num`] GROUP_SHAPIRO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `group_cohomology (G:K group)
     (group_coinduced G h (M:B group#(A->B->B)) act)
                        (group_coinduced_action G) n`;
    `group_cohomology (subgroup_generated (G:K group) h) (M:B group#(A->B->B))
                      (act:K->B->B) n`;
    `group_shapiro_map (G:K group) h (M:B group#(A->B->B)) act n`]
   MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_SIMP_TAC[MODULE_GROUP_COHOMOLOGY] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `sh':(((num->K)->B)->bool)->(((num->K)->K->B)->bool)`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `group_cohomology_map (G:K group) (M:B group#(A->B->B)) act n
      (tr:(K->B)->B) o
    (sh':(((num->K)->B)->bool)->(((num->K)->K->B)->bool))` THEN
  REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `v:(((num->K)->K->B)->bool)` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      (let bd = snd(strip_forall(concl th)) in is_imp bd &&
         (let c = rand bd in is_eq c && is_var(rhs c))))) THEN
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `group_cohomology (G:K group)
      (group_coinduced G h (M:B group#(A->B->B)) act)
                         (group_coinduced_action G) n` THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`;
      `group_coinduced (G:K group) h (M:B group#(A->B->B)) act`;
      `group_coinduced_action G:K->(K->B)->(K->B)`;
      `M:B group#(A->B->B)`; `act:K->B->B`; `tr:(K->B)->B`; `n:num`]
     GROUP_COHOMOLOGY_MAP) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`; `n:num`;
                   `x:((num->K)->B)->bool`]
      GROUP_COHOMOLOGY_RESTRICTION_SHAPIRO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `group_coinduced (G:K group) h (M:B group#(A->B->B)) act`;
      `group_coinduced_action G:K->(K->B)->(K->B)`;
      `group_coinduced_embedding G (act:K->B->B)`; `n:num`]
     GROUP_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((num->K)->B)->bool` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `group_coinduced (G:K group) h (M:B group#(A->B->B)) act`;
      `group_coinduced_action G:K->(K->B)->(K->B)`;
      `M:B group#(A->B->B)`; `act:K->B->B`;
      `group_coinduced_embedding G (act:K->B->B)`; `tr:(K->B)->B`; `n:num`;
      `x:((num->K)->B)->bool`]
     GROUP_COHOMOLOGY_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `M:B group#(A->B->B)`; `act:K->B->B`;
      `(tr:(K->B)->B) o group_coinduced_embedding G (act:K->B->B)`;
      `\m. group_pow (FST(M:B group#(A->B->B))) m
            (CARD(group_cosets (G:K group) h))`;
      `n:num`; `x:((num->K)->B)->bool`]
     GROUP_COHOMOLOGY_MAP_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "tr" THEN ASM_SIMP_TAC[o_THM];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_COHOMOLOGY_MAP_POW THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]]);;

let MODULE_MONOMORPHISM_GROUP_COHOMOLOGY_RESTRICTION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h n.
        group_module r G M act /\ h subgroup_of G /\
        FINITE(group_cosets G h) /\
        ring_unit r (ring_of_num r (CARD(group_cosets G h)))
        ==> module_monomorphism r
             (group_cohomology G M act n,
              group_cohomology (subgroup_generated G h) M act n)
             (group_cohomology_restriction G h M act n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `n:num`]
    GROUP_COHOMOLOGY_CORESTRICTION_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->bool`; `n:num`]
    GROUP_COHOMOLOGY_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_ALT] THEN
  X_GEN_TAC `x:((num->K)->B)->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `group_cohomology (G:K group) (M:B group#(A->B->B))
                    (act:K->B->B) n`;
                 `ring_of_num (r:A ring)
                   (CARD(group_cosets (G:K group) h))`;
                 `x:((num->K)->B)->bool`] MODULE_SMUL_UNIT_EQ_ID) THEN
  ASM_SIMP_TAC[MODULE_GROUP_COHOMOLOGY] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `FST(group_cohomology (G:K group) (M:B group#(A->B->B))
                        (act:K->B->B) n)`;
                 `SND(group_cohomology (G:K group) (M:B group#(A->B->B))
                        (act:K->B->B) n)`] MODULE_OF_NUM_SMUL) THEN
  ASM_SIMP_TAC[PAIR; MODULE_GROUP_COHOMOLOGY] THEN DISCH_THEN(K ALL_TAC) THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th
    (ASSUME `x IN group_carrier(FST(group_cohomology (G:K group)
               (M:B group#(A->B->B)) (act:K->B->B) n))`))]) o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) =
        "group_cohomology_restriction" with Failure _ -> false))
          (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> is_comb(concl th) &&
      rand(concl th) =
      `cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)`)) THEN
  SIMP_TAC[group_homomorphism]);;

(* ------------------------------------------------------------------------- *)
(* The inflation-restriction sequence in degree 2. For N normal in G and a   *)
(* short exact sequence 0 -> M1 -> M2 -> M3 -> 0 of G-modules with H^1(N,M1) *)
(* trivial, the sequence of the modules of N-invariants is short exact. For  *)
(* N normal in G with H^1(N,M) trivial, the sequence                         *)
(*                                                                           *)
(*   0 -> H^2(G/N,M^N) -> H^2(G,M) -> H^2(N,M)                               *)
(*                                                                           *)
(* of inflation and restriction is exact. The proof shifts the dimension     *)
(* with 0 -> M -> Coind M -> M_1 -> 0: the N-invariants of this sequence     *)
(* stay exact, the connecting homomorphisms are injective on H^1(N,M_1),     *)
(* onto H^2(G/N,M^N) and bijective from H^1(G,M_1) to H^2(G,M), and they     *)
(* commute with inflation and restriction; so they carry the sequence in     *)
(* degree 1 for M_1 to degree 2. With the corresponding hypothesis on H^1,   *)
(* the sequence is exact along an epimorphism onto G in the place of the     *)
(* quotient map, and for the transition map of two normal subgroups.         *)
(* ------------------------------------------------------------------------- *)

let GROUP_INVARIANTS_SHORT_EXACT = prove
 (`!r G (M1:B group#(A->B->B)) (act1:K->B->B) (M2:C group#(A->C->C))
    (act2:K->C->C) (M3:D group#(A->D->D)) (act3:K->D->D) u v N.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        N normal_subgroup_of G /\
        trivial_group(FST(group_cohomology (subgroup_generated G N) M1 act1 1))
        ==> short_exact_module_sequence r
             (module_on M1
               (group_invariants (subgroup_generated G N) M1 act1),
              module_on M2
               (group_invariants (subgroup_generated G N) M2 act2),
              module_on M3
               (group_invariants (subgroup_generated G N) M3 act3))
             (u,v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `u:B->C`; `N:K->bool`]
                GROUP_MODULE_HOMOMORPHISM_INVARIANTS_QUOTIENT) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                 `act2:K->C->C`; `M3:D group#(A->D->D)`; `act3:K->D->D`;
                 `v:C->D`; `N:K->bool`]
                GROUP_MODULE_HOMOMORPHISM_INVARIANTS_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun thv -> DISCH_THEN(fun thu ->
    MP_TAC(CONJUNCT1(REWRITE_RULE[group_module_homomorphism] thu)) THEN
    MP_TAC(CONJUNCT1(REWRITE_RULE[group_module_homomorphism] thv)))) THEN
  PURE_REWRITE_TAC[module_on] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `N:K->bool`]
                GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                 `act2:K->C->C`; `N:K->bool`]
                GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M3:D group#(A->D->D)`;
                 `act3:K->D->D`; `N:K->bool`]
                GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]))) THEN
  MP_TAC(REWRITE_RULE[group_module_homomorphism] (ASSUME
   `group_module_homomorphism r G (M1:B group#(A->B->B),M2:C group#(A->C->C))
      (act1:K->B->B,act2:K->C->C) (u:B->C)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "equ")) THEN
  MP_TAC(REWRITE_RULE[group_module_homomorphism] (ASSUME
   `group_module_homomorphism r G (M2:C group#(A->C->C),M3:D group#(A->D->D))
      (act2:K->C->C,act3:K->D->D) (v:C->D)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eqv")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act1:K->B->B`)) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(M1:B group#(A->B->B)))
         ==> (u:B->C) x IN group_carrier(FST(M2:C group#(A->C->C)))) /\
    (!x. x IN group_carrier(FST M2)
         ==> (v:C->D) x IN group_carrier(FST(M3:D group#(A->D->D))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(M1:B group#(A->B->B))) /\
         (!g. g IN N ==> (act1:K->B->B) g x = x)
         ==> (u:B->C) x IN group_carrier(FST(M2:C group#(A->C->C))) /\
             (!g. g IN N ==> (act2:K->C->C) g (u x) = u x)) /\
    (!x. x IN group_carrier(FST M2) /\ (!g. g IN N ==> act2 g x = x)
         ==> (v:C->D) x IN group_carrier(FST(M3:D group#(A->D->D))) /\
             (!g. g IN N ==> (act3:K->D->D) g (v x) = v x))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(u:B->C)((act1:K->B->B) g x)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "equ" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        AP_TERM_TAC THEN ASM_SIMP_TAC[]];
      X_GEN_TAC `x:C` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(v:C->D)((act2:K->C->C) g x)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "eqv" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        AP_TERM_TAC THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(GEN_REWRITE_RULE I [short_exact_module_sequence] (ASSUME
   `short_exact_module_sequence r
     (M1:B group#(A->B->B),M2:C group#(A->C->C),M3:D group#(A->D->D))
     (u:B->C,v:C->D)`)) THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE; MODULE_EPIMORPHISM;
              module_exactness; group_image; group_kernel] THEN
  STRIP_TAC THEN
  REWRITE_TAC[short_exact_module_sequence; MODULE_MONOMORPHISM_INJECTIVE;
              MODULE_EPIMORPHISM; module_exactness;
              group_image; group_kernel; FST] THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ASSUME
     `!x y. x IN group_carrier(FST(M1:B group#(A->B->B))) /\
            y IN group_carrier(FST M1) /\ (u:B->C) x = u y ==> x = y`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `z:C` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:B`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `act2:K->C->C`)) (concl th) &&
          can (find_term ((=) `u:B->C`)) (concl th) &&
          can (find_term ((=) `act1:K->B->B`)) (concl th) &&
          not(can (find_term ((=) `group_carrier(G:K group)`))
                  (concl th)))) THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC
         `IMAGE (u:B->C) (group_carrier(FST(M1:B group#(A->B->B)))) =
          {x | x IN group_carrier (FST(M2:C group#(A->C->C))) /\
               (v:C->D) x = group_id (FST(M3:D group#(A->D->D)))}` THEN
        REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `(u:B->C) y`) THEN
        MATCH_MP_TAC(TAUT `p ==> (p <=> q /\ r) ==> r`) THEN
        EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]];
      STRIP_TAC THEN
      UNDISCH_TAC
       `IMAGE (u:B->C) (group_carrier(FST(M1:B group#(A->B->B)))) =
        {x | x IN group_carrier (FST(M2:C group#(A->C->C))) /\
             (v:C->D) x = group_id (FST(M3:D group#(A->D->D)))}` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `z:C`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 SUBST_ALL_TAC
        ASSUME_TAC)) THEN
      EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(ASSUME
       `!x y. x IN group_carrier(FST(M1:B group#(A->B->B))) /\
              y IN group_carrier(FST M1) /\ (u:B->C) x = u y ==> x = y`) THEN
      ASM_SIMP_TAC[]];
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                   `act2:K->C->C`; `N:K->bool`]
                  GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M3:D group#(A->D->D)`;
                   `act3:K->D->D`; `N:K->bool`]
                  GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:D` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:C`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `act3:K->D->D`)) (concl th) &&
        can (find_term ((=) `v:C->D`)) (concl th) &&
        can (find_term ((=) `act2:K->C->C`)) (concl th) &&
        not(can (find_term ((=) `group_carrier(G:K group)`))
                (concl th)))) THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (N:K->bool)`;
                     `M1:B group#(A->B->B)`; `act1:K->B->B`;
                     `M2:C group#(A->C->C)`; `act2:K->C->C`;
                     `M3:D group#(A->D->D)`; `act3:K->D->D`; `u:B->C`;
                     `v:C->D`; `y:D`]
                    GROUP_INVARIANTS_SHORT_EXACT_SURJECTIVE) THEN
      ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; IN_ELIM_THM] THEN
      ANTS_TAC THENL
       [REWRITE_TAC[group_module_homomorphism] THEN
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
        CONJ_TAC THEN REPEAT STRIP_TAC THENL
         [USE_THEN "equ" MATCH_MP_TAC; USE_THEN "eqv" MATCH_MP_TAC] THEN
        ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
        MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]]]]);;

let GROUP_COHOMOLOGY_INFLATION_RESTRICTION_2 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N.
        group_module r G M act /\ N normal_subgroup_of G /\
        trivial_group(FST(group_cohomology (subgroup_generated G N) M act 1))
        ==> module_monomorphism r
             (group_cohomology (quotient_group G N)
               (module_on M (group_invariants (subgroup_generated G N) M act))
               (group_quotient_action act) 2,
              group_cohomology G M act 2)
             (group_cohomology_inflation G N M act 2) /\
            module_exactness r
             (group_cohomology (quotient_group G N)
               (module_on M (group_invariants (subgroup_generated G N) M act))
               (group_quotient_action act) 2,
              group_cohomology G M act 2,
              group_cohomology (subgroup_generated G N) M act 2)
             (group_cohomology_inflation G N M act 2,
              group_cohomology_restriction G N M act 2)`,
  let mentions s tm =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s)) tm in
  let head s tm =
    try fst(dest_const(fst(strip_comb tm))) = s with Failure _ -> false in
  let kerform s th =
    let c = concl th in
    is_forall c &&
    (let x,bd = dest_forall c in
     is_imp bd &&
     (let a,b = dest_imp bd in is_eq b && lhs b = x && mentions s a)) in
  let compat s th =
    let c = concl th in
    is_forall c && mentions s c && mentions "group_connecting_map" c &&
    (let _,bd = dest_forall c in is_imp bd && is_eq(rand bd)) in
  let modhom s suc th =
    let c = concl th in
    head "module_homomorphism" c && mentions s c &&
    (if s = "group_connecting_map" then mentions "quotient_group" c
     else mentions "SUC" c = suc) in
  PURE_REWRITE_TAC[module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `2 = SUC 1`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] GROUP_DIMENSION_SHIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] GROUP_DIMENSION_SHIFT_SHORT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `C = group_coinduced G {group_id G} (M:B group#(A->B->B))
                                 (\g:K x:B. x)` THEN
  ABBREV_TAC `S = group_dimension_shift G (M:B group#(A->B->B))
                                       (act:K->B->B)` THEN
  ABBREV_TAC `sact = group_dimension_shift_action G (M:B group#(A->B->B))
                                                 (act:K->B->B)` THEN
  ABBREV_TAC `e = group_coinduced_embedding G (act:K->B->B):B->K->B` THEN
  ABBREV_TAC `q = group_dimension_shift_projection G (M:B group#(A->B->B))
                                                  (act:K->B->B)` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module r (subgroup_generated G (N:K->bool)) (M:B group#(A->B->B))
      (act:K->B->B) /\
    group_module r (subgroup_generated G N)
      (C:(K->B)group#(A->(K->B)->K->B)) (group_coinduced_action G) /\
    group_module r (subgroup_generated G N)
      (S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool)))
      (sact:K->((K->B)->bool)->((K->B)->bool)) /\
    group_module_homomorphism r (subgroup_generated G N) (M,C)
      (act,group_coinduced_action G) (e:B->K->B) /\
    group_module_homomorphism r (subgroup_generated G N) (C,S)
      (group_coinduced_action G,sact) (q:(K->B)->((K->B)->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                 GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `trivial_group(FST(group_cohomology (subgroup_generated G (N:K->bool))
      (C:(K->B)group#(A->(K->B)->K->B)) (group_coinduced_action G) 1))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `C:(K->B)group#(A->(K->B)->K->B)`)) THEN
    MATCH_MP_TAC TRIVIAL_GROUP_COHOMOLOGY_COINDUCED_SUBGROUP THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    ASM_MESON_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(group_cohomology (subgroup_generated G N)
               (S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool)))
               (sact:K->((K->B)->bool)->((K->B)->bool)) 1)) /\
        group_connecting_map (subgroup_generated G (N:K->bool))
          (M:B group#(A->B->B),C:(K->B)group#(A->(K->B)->K->B))
          (act:K->B->B,group_coinduced_action G)
          (e:B->K->B,q:(K->B)->((K->B)->bool)) 1 y =
        group_id(FST(group_cohomology (subgroup_generated G N) M act (SUC 1)))
        ==> y = group_id(FST(group_cohomology
                             (subgroup_generated G N) S sact 1))`
  ASSUME_TAC THENL
   [(X_GEN_TAC `y:((num->K)->((K->B)->bool))->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (N:K->bool)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`;
                   `C:(K->B)group#(A->(K->B)->K->B)`;
                   `group_coinduced_action (G:K group):K->(K->B)->K->B`;
                   `S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool))`;
                   `sact:K->((K->B)->bool)->((K->B)->bool)`;
                   `e:B->K->B`; `q:(K->B)->((K->B)->bool)`]
                  GROUP_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `1` o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[module_exactness; group_image; group_kernel] THEN
    DISCH_THEN(MP_TAC o AP_TERM
      `\s. (y:((num->K)->((K->B)->bool))->bool) IN s` o CONJUNCT2 o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    UNDISCH_TAC
     `trivial_group(FST(group_cohomology (subgroup_generated G (N:K->bool))
        (C:(K->B)group#(A->(K->B)->K->B)) (group_coinduced_action G) 1))` THEN
    REWRITE_TAC[trivial_group] THEN DISCH_THEN SUBST1_TAC) THEN
    (REWRITE_TAC[IN_SING; UNWIND_THM2]) THEN
    (REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC
     `c:((num->K)->(K->B))->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
      MP_TAC(ISPECL
       [`r:A ring`; `subgroup_generated G (N:K->bool)`;
        `C:(K->B)group#(A->(K->B)->K->B)`;
        `group_coinduced_action (G:K group):K->(K->B)->K->B`;
        `S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool))`;
        `sact:K->((K->B)->bool)->((K->B)->bool)`;
        `q:(K->B)->((K->B)->bool)`; `1`] GROUP_COHOMOLOGY_MAP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        CONJUNCT1) THEN
      SIMP_TAC[group_homomorphism]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `C:(K->B)group#(A->(K->B)->K->B)`;
                 `group_coinduced_action (G:K group):K->(K->B)->K->B`;
                 `e:B->K->B`; `N:K->bool`]
                GROUP_MODULE_HOMOMORPHISM_INVARIANTS_QUOTIENT) THEN
  ASM_REWRITE_TAC[module_on] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `C:(K->B)group#(A->(K->B)->K->B)`;
                 `group_coinduced_action (G:K group):K->(K->B)->K->B`;
                 `S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool))`;
                 `sact:K->((K->B)->bool)->((K->B)->bool)`;
                 `q:(K->B)->((K->B)->bool)`; `N:K->bool`]
                GROUP_MODULE_HOMOMORPHISM_INVARIANTS_QUOTIENT) THEN
  ASM_REWRITE_TAC[module_on] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `C:(K->B)group#(A->(K->B)->K->B)`;
                 `group_coinduced_action (G:K group):K->(K->B)->K->B`;
                 `S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool))`;
                 `sact:K->((K->B)->bool)->((K->B)->bool)`;
                 `e:B->K->B`; `q:(K->B)->((K->B)->bool)`; `N:K->bool`]
                GROUP_INVARIANTS_SHORT_EXACT) THEN
  ASM_REWRITE_TAC[module_on] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:K->bool`] GROUP_MODULE_QUOTIENT_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `C:(K->B)group#(A->(K->B)->K->B)`;
                 `group_coinduced_action (G:K group):K->(K->B)->K->B`;
                 `N:K->bool`] GROUP_MODULE_QUOTIENT_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool))`;
                 `sact:K->((K->B)->bool)->((K->B)->bool)`;
                 `N:K->bool`] GROUP_MODULE_QUOTIENT_GROUP) THEN
  ASM_REWRITE_TAC[module_on] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(group_cohomology (quotient_group G (N:K->bool))
          (subgroup_generated (FST(M:B group#(A->B->B)))
            (group_invariants (subgroup_generated G N) M (act:K->B->B)),SND M)
          (group_quotient_action act) (SUC 1)))
        ==> ?z. z IN group_carrier(FST(group_cohomology (quotient_group G N)
                  (subgroup_generated
              (FST(S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool))))
                    (group_invariants (subgroup_generated G N) S
                       (sact:K->((K->B)->bool)->((K->B)->bool))),SND S)
                  (group_quotient_action sact) 1)) /\
                group_connecting_map (quotient_group G N)
                  ((subgroup_generated (FST M)
                     (group_invariants (subgroup_generated G N) M act),SND M),
                   (subgroup_generated (FST(C:(K->B)group#(A->(K->B)->K->B)))
                     (group_invariants (subgroup_generated G N) C
                        (group_coinduced_action G)),SND C))
                  (group_quotient_action act,
                   group_quotient_action (group_coinduced_action G))
                  (e:B->K->B,q:(K->B)->((K->B)->bool)) 1 z = w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:((num->K->bool)->B)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `quotient_group G (N:K->bool)`;
      `(subgroup_generated (FST(M:B group#(A->B->B)))
         (group_invariants (subgroup_generated G (N:K->bool)) M
            (act:K->B->B)),SND M)`;
      `group_quotient_action (act:K->B->B)`;
      `(subgroup_generated (FST(C:(K->B)group#(A->(K->B)->K->B)))
         (group_invariants (subgroup_generated G (N:K->bool)) C
            (group_coinduced_action G)),SND C)`;
      `group_quotient_action (group_coinduced_action (G:K group):
         K->(K->B)->K->B)`;
      `(subgroup_generated
         (FST(S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool))))
         (group_invariants (subgroup_generated G (N:K->bool)) S
            (sact:K->((K->B)->bool)->((K->B)->bool))),SND S)`;
      `group_quotient_action (sact:K->((K->B)->bool)->((K->B)->bool))`;
      `e:B->K->B`; `q:(K->B)->((K->B)->bool)`]
     GROUP_COHOMOLOGY_LONG_EXACT_SEQUENCE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `1` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[module_exactness; group_image; group_kernel] THEN
    DISCH_THEN(MP_TAC o AP_TERM
      `\s. (w:((num->K->bool)->B)->bool) IN s` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    (MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`;
                 `N:K->bool`; `SUC 1`]
                TRIVIAL_GROUP_COHOMOLOGY_COINDUCED_INVARIANTS) THEN
      ASM_REWRITE_TAC[NOT_SUC; module_on] THEN
      ANTS_TAC THENL
       [ASM_MESON_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
      REWRITE_TAC[trivial_group] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
         [`r:A ring`; `quotient_group G (N:K->bool)`;
          `(subgroup_generated (FST(M:B group#(A->B->B)))
             (group_invariants (subgroup_generated G (N:K->bool)) M
                (act:K->B->B)),SND M)`;
          `group_quotient_action (act:K->B->B)`;
          `(subgroup_generated (FST(C:(K->B)group#(A->(K->B)->K->B)))
             (group_invariants (subgroup_generated G (N:K->bool)) C
                (group_coinduced_action G)),SND C)`;
          `group_quotient_action (group_coinduced_action (G:K group):
             K->(K->B)->K->B)`;
          `e:B->K->B`; `SUC 1`] GROUP_COHOMOLOGY_MAP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `w:((num->K->bool)->B)->bool` o
        MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
      ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MESON_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(group_cohomology G
              (S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool)))
              (sact:K->((K->B)->bool)->((K->B)->bool)) 1))
        ==> group_connecting_map (subgroup_generated G (N:K->bool))
              (M:B group#(A->B->B),C:(K->B)group#(A->(K->B)->K->B))
              (act:K->B->B,group_coinduced_action G)
              (e:B->K->B,q:(K->B)->((K->B)->bool)) 1
              (group_cohomology_restriction G N S sact 1 y) =
            group_cohomology_restriction G N M act (SUC 1)
              (group_connecting_map G (M,C) (act,group_coinduced_action G)
                 (e,q) 1 y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_cohomology_restriction] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NATURALITY_GROUP_CONNECTING_MAP THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`;
      `S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool))`;
      `sact:K->((K->B)->bool)->((K->B)->bool)`; `\x:K->B. x`] THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_INCLUSION; MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:K->bool`]
                GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `C:(K->B)group#(A->(K->B)->K->B)`;
                 `group_coinduced_action (G:K group):K->(K->B)->K->B`;
                 `N:K->bool`] GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool))`;
                 `sact:K->((K->B)->bool)->((K->B)->bool)`;
                 `N:K->bool`] GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(group_cohomology (quotient_group G (N:K->bool))
                  (subgroup_generated
              (FST(S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool))))
                    (group_invariants (subgroup_generated G N) S
                       (sact:K->((K->B)->bool)->((K->B)->bool))),SND S)
                  (group_quotient_action sact) 1))
        ==> group_connecting_map G
              (M:B group#(A->B->B),C:(K->B)group#(A->(K->B)->K->B))
              (act:K->B->B,group_coinduced_action G)
              (e:B->K->B,q:(K->B)->((K->B)->bool)) 1
              (group_cohomology_inflation G N S sact 1 z) =
            group_cohomology_inflation G N M act (SUC 1)
              (group_connecting_map (quotient_group G N)
                ((subgroup_generated (FST M)
                   (group_invariants (subgroup_generated G N) M act),SND M),
                 (subgroup_generated (FST C)
                   (group_invariants (subgroup_generated G N) C
                      (group_coinduced_action G)),SND C))
                (group_quotient_action act,
                 group_quotient_action (group_coinduced_action G))
                (e,q) 1 z)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_cohomology_inflation] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NATURALITY_GROUP_CONNECTING_MAP THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`;
      `(subgroup_generated
         (FST(S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool))))
         (group_invariants (subgroup_generated G (N:K->bool)) S
            (sact:K->((K->B)->bool)->((K->B)->bool))),SND S)`;
      `group_quotient_action (sact:K->((K->B)->bool)->((K->B)->bool))`;
      `\x:K->B. x`] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET] THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC(PURE_REWRITE_RULE[module_on]
          MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
        REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN NO_TAC) THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_QUOTIENT_ACTION THEN
    EXISTS_TAC `r:A ring` THEN
    FIRST [EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
           EXISTS_TAC `C:(K->B)group#(A->(K->B)->K->B)` THEN
           ASM_REWRITE_TAC[] THEN NO_TAC;
           EXISTS_TAC
            `S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool))` THEN
           ASM_REWRITE_TAC[] THEN NO_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool))`;
                 `sact:K->((K->B)->bool)->((K->B)->bool)`; `N:K->bool`]
                GROUP_COHOMOLOGY_INFLATION_RESTRICTION_1) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_ALT; module_exactness; module_on] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `1` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "module_isomorphism"
                             with Failure _ -> false)) (concl th))) THEN
  REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(REWRITE_RULE[GROUP_ISOMORPHISM]
      (MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `1` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "module_epimorphism"
                             with Failure _ -> false)) (concl th))) THEN
  REWRITE_TAC[MODULE_EPIMORPHISM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:K->bool`; `SUC 1`]
                GROUP_COHOMOLOGY_INFLATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `N:K->bool`; `SUC 1`]
                GROUP_COHOMOLOGY_RESTRICTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool))`;
                 `sact:K->((K->B)->bool)->((K->B)->bool)`; `N:K->bool`; `1`]
                GROUP_COHOMOLOGY_INFLATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`;
                 `S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool))`;
                 `sact:K->((K->B)->bool)->((K->B)->bool)`; `N:K->bool`; `1`]
                GROUP_COHOMOLOGY_RESTRICTION) THEN
  ASM_REWRITE_TAC[module_on] THEN
  REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
    check (is_conj o concl))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group (G:K group) N`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated (G:K group) N) M act),SND M)`;
    `group_quotient_action(act:K->B->B)`;
    `(subgroup_generated (FST(C:(K->B)group#(A->(K->B)->K->B)))
       (group_invariants (subgroup_generated (G:K group) N) C
          (group_coinduced_action G)),SND C)`;
    `group_quotient_action(group_coinduced_action G:K->(K->B)->K->B)`;
    `(subgroup_generated
       (FST(S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool))))
       (group_invariants (subgroup_generated (G:K group) N) S sact),SND S)`;
    `group_quotient_action(sact:K->((K->B)->bool)->((K->B)->bool))`;
    `e:B->K->B`; `q:(K->B)->((K->B)->bool)`; `1`] GROUP_CONNECTING_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:((num->K->bool)->B)->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:((num->K->bool)->B)->bool` o
      check (fun th -> is_forall(concl th) &&
                       (let bd = snd(dest_forall(concl th)) in
                        is_imp bd && is_exists(rand bd)))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:((num->K->bool)->((K->B)->bool))->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    SUBGOAL_THEN
     `z = group_id(FST(group_cohomology (quotient_group (G:K group) N)
            (subgroup_generated
              (FST(S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool))))
              (group_invariants (subgroup_generated G N) S sact),SND S)
            (group_quotient_action sact) 1))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o
        check (kerform "group_cohomology_inflation")) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        let c = concl th in
        is_forall c &&
        (let xs,bd = strip_forall c in
         length xs = 2 && is_imp bd && mentions
           "group_connecting_map" bd))) THEN
      REWRITE_TAC[GROUP_ID] THEN CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
          check (modhom "group_cohomology_inflation" false)) THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM(fun th ->
          if head "group_homomorphism" (concl th) &&
             mentions "group_connecting_map" (concl th)
          then REWRITE_TAC[REWRITE_RULE[group_homomorphism] th]
          else NO_TAC) THEN
        FIRST_ASSUM(MP_TAC o
          SPEC `z:((num->K->bool)->((K->B)->bool))->bool` o
          check (compat "group_cohomology_inflation")) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        ASM_REWRITE_TAC[]];
      FIRST_ASSUM(MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (modhom "group_connecting_map" false)) THEN
      SIMP_TAC[group_homomorphism]];
    REWRITE_TAC[group_image; group_kernel] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:((num->K->bool)->B)->bool` THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
          check (modhom "group_cohomology_inflation" true)) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC(ISPEC `r:A ring` (PURE_REWRITE_RULE[module_on]
          GROUP_COHOMOLOGY_RESTRICTION_INFLATION_ZERO)) THEN
        ASM_REWRITE_TAC[NOT_SUC]];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `x:((num->K)->B)->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:((num->K)->B)->bool` o
      REWRITE_RULE[EXTENSION] o
      check (fun th -> is_eq(concl th) && head "IMAGE" (lhs(concl th)))) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:((num->K)->((K->B)->bool))->bool`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `group_cohomology_restriction (G:K group) N
        (S:((K->B)->bool)group#(A->((K->B)->bool)->((K->B)->bool))) sact 1
        (y:((num->K)->((K->B)->bool))->bool) =
      group_id(FST(group_cohomology (subgroup_generated G N) S sact 1))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (kerform "group_connecting_map")) THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
          check (modhom "group_cohomology_restriction" false)) THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM(MP_TAC o SPEC `y:((num->K)->((K->B)->bool))->bool` o
          check (compat "group_cohomology_restriction")) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:((num->K)->((K->B)->bool))->bool` o
      REWRITE_RULE[EXTENSION; group_image; group_kernel] o
      check (fun th -> is_eq(concl th) && head "group_image"
             (lhs(concl th)))) THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:((num->K->bool)->((K->B)->bool))->bool`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    FIRST_ASSUM(MP_TAC o SPEC `z:((num->K->bool)->((K->B)->bool))->bool` o
      check (compat "group_cohomology_inflation")) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    W(fun (asl,w) -> let _,bd = dest_exists w in
         EXISTS_TAC (rand(lhs(lhand bd)))) THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (modhom "group_connecting_map" false)) THEN
    ASM_REWRITE_TAC[]]);;

(* The sequence in degree 2 along an epimorphism: for p, f and h as in       *)
(* GROUP_COMPATIBLE_COHOMOLOGY_MAP_EPIMORPHISM and H^1(h,N) trivial, the map *)
(* of the pair (p,f) and the restriction to h form an exact sequence         *)
(* 0 -> H^2(G,M) -> H^2(G',N) -> H^2(h,N).                                   *)
let GROUP_COHOMOLOGY_COMPATIBLE_INFLATION_RESTRICTION_2 = prove
 (`!r G' G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':L->C->C) (p:L->K) f h.
        group_module r G M act /\ group_module r G' N act' /\
        group_epimorphism (G',G) p /\ group_kernel (G',G) p = h /\
        module_monomorphism r (M,N) f /\
        group_image (FST M,FST N) f =
        group_invariants (subgroup_generated G' h) N act' /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> f(act (p g) x) = act' g (f x)) /\
        trivial_group(FST(group_cohomology (subgroup_generated G' h) N act' 1))
        ==> module_monomorphism r
             (group_cohomology G M act 2,group_cohomology G' N act' 2)
             (group_compatible_cohomology_map G' N act' 2 p f) /\
            module_exactness r
             (group_cohomology G M act 2,group_cohomology G' N act' 2,
              group_cohomology (subgroup_generated G' h) N act' 2)
             (group_compatible_cohomology_map G' N act' 2 p f,
              group_cohomology_restriction G' h N act' 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_epimorphism])
  THEN
  SUBGOAL_THEN `(h:L->bool) normal_subgroup_of G'` ASSUME_TAC THENL
   [ASM_MESON_TAC[NORMAL_SUBGROUP_GROUP_KERNEL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G':L group`; `G:K group`; `M:B group#(A->B->B)`;
    `act:K->B->B`; `N:C group#(A->C->C)`; `act':L->C->C`; `p:L->K`;
    `f:B->C`; `h:L->bool`; `2`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `i = group_compatible_cohomology_map (quotient_group G' h)
         (module_on (N:C group#(A->C->C))
           (group_invariants (subgroup_generated G' h) N (act':L->C->C)))
         (group_quotient_action act') 2 (\X. (p:L->K)(@g. g IN X))
         (f:B->C)` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM)
   (LABEL_TAC "fac")) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G':L group`; `N:C group#(A->C->C)`;
                 `act':L->C->C`; `h:L->bool`]
    GROUP_COHOMOLOGY_INFLATION_RESTRICTION_2) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE; module_exactness] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ex")))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G':L group`; `G:K group`; `M:B group#(A->B->B)`;
    `act:K->B->B`; `N:C group#(A->C->C)`; `act':L->C->C`; `p:L->K`;
    `f:B->C`; `2`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  FIRST_ASSUM(fun th ->
    ASM_REWRITE_TAC[MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM th]) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[FUN_IN_IMAGE];
    USE_THEN "ex" (SUBST1_TAC o SYM) THEN REWRITE_TAC[group_image] THEN
    MATCH_MP_TAC(SET_RULE
     `!h:A->B. (!x. x IN s ==> (f:A->C) x = g(h x)) /\ IMAGE h s = t
               ==> IMAGE f s = IMAGE g t`) THEN
    EXISTS_TAC
     `i:(((num->K)->B)->bool)->((num->L->bool)->C)->bool` THEN
    ASM_REWRITE_TAC[]]);;

(* In particular, for V inside U, both normal in G, and H^1(U/V,M^V)         *)
(* trivial, the transition map and the restriction to U/V form an exact      *)
(* sequence 0 -> H^2(G/U,M^U) -> H^2(G/V,M^V) -> H^2(U/V,M^V).               *)
let GROUP_INFLATION_TRANSITION_RESTRICTION_2 = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) U V.
        group_module r G M act /\
        U normal_subgroup_of G /\ V normal_subgroup_of G /\ V SUBSET U /\
        trivial_group(FST(group_cohomology
          (quotient_group (subgroup_generated G U) V)
          (module_on M (group_invariants (subgroup_generated G V) M act))
          (group_quotient_action act) 1))
        ==> module_monomorphism r
             (group_cohomology (quotient_group G U)
               (module_on M (group_invariants (subgroup_generated G U) M act))
               (group_quotient_action act) 2,
              group_cohomology (quotient_group G V)
               (module_on M (group_invariants (subgroup_generated G V) M act))
               (group_quotient_action act) 2)
             (group_inflation_transition G U V M act 2) /\
            module_exactness r
             (group_cohomology (quotient_group G U)
               (module_on M (group_invariants (subgroup_generated G U) M act))
               (group_quotient_action act) 2,
              group_cohomology (quotient_group G V)
               (module_on M (group_invariants (subgroup_generated G V) M act))
               (group_quotient_action act) 2,
              group_cohomology (quotient_group (subgroup_generated G U) V)
               (module_on M (group_invariants (subgroup_generated G V) M act))
               (group_quotient_action act) 2)
             (group_inflation_transition G U V M act 2,
              group_cohomology_restriction (quotient_group G V)
               {right_coset G V x | x IN U}
               (module_on M (group_invariants (subgroup_generated G V) M act))
               (group_quotient_action act) 2)`,
  PURE_REWRITE_TAC[module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(U:K->bool) subgroup_of G /\ (V:K->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `U:K->bool`; `V:K->bool`]
    QUOTIENT_GROUP_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
  REWRITE_TAC[group_inflation_transition; module_on] THEN
  MATCH_MP_TAC GROUP_COHOMOLOGY_COMPATIBLE_INFLATION_RESTRICTION_2 THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `V:K->bool`]
    (PURE_REWRITE_RULE[module_on] GROUP_QUOTIENT_TRANSITION_COMPATIBLE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[FST] THEN
  MP_TAC(ISPECL [`G:K group`; `U:K->bool`; `V:K->bool`]
    QUOTIENT_GROUP_TRANSITION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[group_epimorphism] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism]);
      ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `Y:K->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `x:K` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `right_coset G V (x:K)` THEN ASM_SIMP_TAC[] THEN
    EXISTS_TAC `x:K` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[group_kernel] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `X:K->bool` THEN ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:K` STRIP_ASSUME_TAC)
        MP_TAC) THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP] THEN DISCH_TAC THEN
      EXISTS_TAC `x:K` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `x:K` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(x:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP] THEN
      EXISTS_TAC `x:K` THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    REWRITE_TAC[group_image; IMAGE_ID; FST] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `U:K->bool`; `V:K->bool`]
      (PURE_REWRITE_RULE[module_on] GROUP_INVARIANTS_QUOTIENT_SUBGROUP)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `U:K->bool`]
      GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The action by conjugation on the cohomology of a normal subgroup. For N   *)
(* normal in G and g in G, the compatible pair (x |-> g^-1 x g, act g) gives *)
(* an r-linear map of H^n(N,M) (group_cohomology_conjugation), which takes   *)
(* the class of c to the class of t |-> g c(g^-1 t g) and makes H^n(N,M) a   *)
(* G-module. For subgroups D and D' of G with g^-1 D' g inside D, the same   *)
(* pair gives a map from H^n(D,M) to H^n(D',M) that takes the restriction to *)
(* D of a class of H^n(G,M) to the restriction to D' of its conjugate. On    *)
(* cocycles of degree 1 and 2 the difference of a cocycle and its conjugate  *)
(* is an explicit coboundary. Conjugation by an element of G itself is the   *)
(* identity of H^n(G,M) in every degree: in degree 0 a class is given by an  *)
(* invariant element, and the connecting homomorphism of the shifting        *)
(* sequence is onto and commutes with conjugation. Hence N acts trivially on *)
(* H^n(N,M), so that H^n(N,M) is a module for G/N, and restriction maps      *)
(* H^n(G,M) into its invariants.                                             *)
(* ------------------------------------------------------------------------- *)

let group_cohomology_conjugation = new_definition
 `group_cohomology_conjugation (G:K group) N (M:B group#(A->B->B))
                               (act:K->B->B) n g =
        group_compatible_cohomology_map (subgroup_generated G N) M act n
         (\x. group_mul G (group_inv G g) (group_mul G x g)) (act g)`;;

let GROUP_COHOMOLOGY_CONJUGATION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N n g.
        group_module r G M act /\ N normal_subgroup_of G /\
        g IN group_carrier G
        ==> module_homomorphism r
             (group_cohomology (subgroup_generated G N) M act n,
              group_cohomology (subgroup_generated G N) M act n)
             (group_cohomology_conjugation G N M act n g) /\
            (!c. c IN group_cocycles (subgroup_generated G N) M act n
                 ==> RESTRICTION (group_tuples (subgroup_generated G N) n)
                      (\t. act g (c(\i. group_mul G (group_inv G g)
                                                 (group_mul G (t i) g)))) IN
                     group_cocycles (subgroup_generated G N) M act n) /\
            (!c. c IN group_cocycles (subgroup_generated G N) M act n
                 ==> group_cohomology_conjugation G N M act n g
                      (group_cohomology_class (subgroup_generated G N) M act n
                        c) =
                     group_cohomology_class (subgroup_generated G N) M act n
                      (RESTRICTION (group_tuples (subgroup_generated G N) n)
                        (\t. act g (c(\i. group_mul G (group_inv G g)
                                                   (group_mul G (t i) g))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `group_module r (subgroup_generated G N) (M:B group#(A->B->B))
                 (act:K->B->B) /\
    group_homomorphism (subgroup_generated G N,subgroup_generated G N)
     (\x:K. group_mul G (group_inv G g) (group_mul G x g)) /\
    module_homomorphism r (M,M) ((act:K->B->B) g) /\
    (!h x. h IN group_carrier(subgroup_generated G N) /\
           x IN group_carrier(FST M)
           ==> act g (act (group_mul G (group_inv G g) (group_mul G h g)) x) =
               act h (act g x))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; GROUP_HOMOMORPHISM;
                 SUBSET; FORALL_IN_IMAGE; CONJUNCT2 SUBGROUP_GENERATED] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      MATCH_MP_TAC IN_NORMAL_SUBGROUP_CONJUGATE_INV THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(GROUP_RULE
       `group_mul G (group_inv G g) (group_mul G (group_mul G x y) g) =
        group_mul G (group_mul G (group_inv G g) (group_mul G x g))
                    (group_mul G (group_inv G g) (group_mul G (y:K) g))`) THEN
      ASM SET_TAC[];
      UNDISCH_TAC `group_module r (G:K group) (M:B group#(A->B->B))
                                (act:K->B->B)` THEN
      REWRITE_TAC[group_module] THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`h:K`; `x:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(h:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(MATCH_MP
       GROUP_MODULE_ACTION (ASSUME `group_module r (G:K group)
                                    (M:B group#(A->B->B)) (act:K->B->B)`))))))
      THEN DISCH_THEN(fun th ->
        MP_TAC(SPECL [`g:K`;
                      `group_mul G (group_inv G g) (group_mul G h g):K`;
                      `x:B`] th) THEN
        MP_TAC(SPECL [`h:K`; `g:K`; `x:B`] th)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
                      DISCH_THEN(SUBST1_TAC o SYM)] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC(GROUP_RULE
       `group_mul G g (group_mul G (group_inv G g) (group_mul G h g)) =
        group_mul G (h:K) g`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[group_cohomology_conjugation] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`r:A ring`; `subgroup_generated G (N:K->bool)`;
    `subgroup_generated G (N:K->bool)`; `M:B group#(A->B->B)`;
    `act:K->B->B`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `\x:K. group_mul G (group_inv G g) (group_mul G x g)`;
    `(act:K->B->B) g`; `n:num`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP)) THEN
  ASM_REWRITE_TAC[group_compatible_cochain_map; o_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:(num->K)->B` THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`r:A ring`; `subgroup_generated G (N:K->bool)`;
    `subgroup_generated G (N:K->bool)`; `M:B group#(A->B->B)`;
    `act:K->B->B`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `\x:K. group_mul G (group_inv G g) (group_mul G x g)`;
    `(act:K->B->B) g`; `n:num`; `c:(num->K)->B`]
   GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES)) THEN
  ASM_REWRITE_TAC[group_compatible_cochain_map; o_DEF]);;

let GROUP_MODULE_COHOMOLOGY_CONJUGATION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N n.
        group_module r G M act /\ N normal_subgroup_of G
        ==> group_module r G
             (group_cohomology (subgroup_generated G N) M act n)
             (group_cohomology_conjugation G N M act n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `group_module r (subgroup_generated G N) (M:B group#(A->B->B))
                 (act:K->B->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN group_cocycles (subgroup_generated G N) (M:B group#(A->B->B))
                            (act:K->B->B) n
        ==> (!t. t IN group_tuples (subgroup_generated G N) n
                 ==> c t IN group_carrier(FST M)) /\
            (!s t. (!i. i < n ==> s i = t i) ==> c s = c t) /\
            RESTRICTION (group_tuples (subgroup_generated G N) n) c =
            (c:(num->K)->B)`
  MP_TAC THENL
   [X_GEN_TAC `c:(num->K)->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(c:(num->K)->B) IN group_carrier(FST(group_cochains
        (subgroup_generated G N) (M:B group#(A->B->B)) n))`
    MP_TAC THENL
     [UNDISCH_TAC `(c:(num->K)->B) IN group_cocycles (subgroup_generated G N)
                     (M:B group#(A->B->B)) (act:K->B->B) n` THEN
      SIMP_TAC[group_cocycles; group_kernel; IN_ELIM_THM];
      SIMP_TAC[IN_GROUP_COCHAINS] THEN
      SIMP_TAC[RESTRICTION_FIXPOINT] THEN MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun coc ->
  REWRITE_TAC[group_module; group_action] THEN
  ASM_SIMP_TAC[MODULE_GROUP_COHOMOLOGY] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th]) o
    check (fun th -> rator(concl th) =
      `group_module r (subgroup_generated G (N:K->bool))
                    (M:B group#(A->B->B))`)) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN X_GEN_TAC `c:(num->K)->B` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `N:K->bool`; `n:num`; `g:K`]
                  GROUP_COHOMOLOGY_CONJUGATION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC
     `RESTRICTION (group_tuples (subgroup_generated G N) n)
       (\t. (act:K->B->B) g ((c:(num->K)->B)
              (\i. group_mul G (group_inv G g) (group_mul G (t i) g))))` THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `c:(num->K)->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `N:K->bool`; `n:num`; `group_id G:K`]
                  GROUP_COHOMOLOGY_CONJUGATION) THEN
    ASM_SIMP_TAC[GROUP_ID] THEN DISCH_THEN(K ALL_TAC) THEN
    AP_TERM_TAC THEN
    MP_TAC(SPEC `c:(num->K)->B` coc) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `c(\i. group_mul G (group_inv G (group_id G))
                        (group_mul G ((t:num->K) i) (group_id G))) =
      (c:(num->K)->B) t`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      UNDISCH_TAC `(t:num->K) IN group_tuples (subgroup_generated G N) n` THEN
      ASM_SIMP_TAC[IN_GROUP_TUPLES; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(t:num->K) i IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID; GROUP_MUL_LID; GROUP_ID];
      ASM_SIMP_TAC[]];
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN X_GEN_TAC `h:K` THEN DISCH_TAC THEN
    X_GEN_TAC `c:(num->K)->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `N:K->bool`; `n:num`; `h:K`]
                  GROUP_COHOMOLOGY_CONJUGATION) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `N:K->bool`; `n:num`; `g:K`]
                  GROUP_COHOMOLOGY_CONJUGATION) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `N:K->bool`; `n:num`; `group_mul G g h:K`]
                  GROUP_COHOMOLOGY_CONJUGATION) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    DISCH_THEN(K ALL_TAC) THEN DISCH_TAC THEN DISCH_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!i. i < n ==> ((t:num->K) i) IN N /\ t i IN group_carrier G`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(t:num->K) IN group_tuples (subgroup_generated G N) n` THEN
      ASM_SIMP_TAC[IN_GROUP_TUPLES; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\i. group_mul G (group_inv G g) (group_mul G ((t:num->K) i) g)) IN
      group_tuples (subgroup_generated G N) n`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_GROUP_TUPLES; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC IN_NORMAL_SUBGROUP_CONJUGATE_INV THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MP_TAC(SPEC `c:(num->K)->B` coc) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `c(\i. group_mul G (group_inv G (group_mul G g h))
                        (group_mul G ((t:num->K) i) (group_mul G g h))) =
      (c:(num->K)->B)
       (\i. group_mul G (group_inv G h)
             (group_mul G (group_mul G (group_inv G g)
                                       (group_mul G (t i) g)) h))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC(GROUP_RULE
       `group_mul G (group_inv G (group_mul G g h))
                    (group_mul G x (group_mul G g h)) =
        group_mul G (group_inv G h)
         (group_mul G (group_mul G (group_inv G g) (group_mul G x g))
                      (h:K))`) THEN
      ASM_SIMP_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        length(fst(strip_forall(concl th))) = 3 &&
        can (find_term ((=) `(act:K->B->B) (group_mul G g h)`))
            (concl(SPECL [`g:K`; `h:K`; `x:B`] th)))) THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[IN_GROUP_TUPLES] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC IN_NORMAL_SUBGROUP_CONJUGATE_INV THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC IN_NORMAL_SUBGROUP_CONJUGATE_INV THEN
      ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `N:K->bool`; `n:num`; `g:K`]
                  GROUP_COHOMOLOGY_CONJUGATION) THEN
    ASM_SIMP_TAC[]]));;

let GROUP_COHOMOLOGY_RESTRICTION_CONJUGATION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) D D' g n.
        group_module r G M act /\ D subgroup_of G /\ D' subgroup_of G /\
        g IN group_carrier G /\
        (!s. s IN D' ==> group_mul G (group_inv G g) (group_mul G s g) IN D)
        ==> module_homomorphism r
             (group_cohomology (subgroup_generated G D) M act n,
              group_cohomology (subgroup_generated G D') M act n)
             (group_compatible_cohomology_map (subgroup_generated G D') M act n
               (\s. group_mul G (group_inv G g) (group_mul G s g)) (act g)) /\
            !x. x IN group_carrier(FST(group_cohomology G M act n))
                ==> group_compatible_cohomology_map
                     (subgroup_generated G D') M act n
                     (\s. group_mul G (group_inv G g) (group_mul G s g))
                     (act g)
                     (group_cohomology_restriction G D M act n x) =
                    group_cohomology_restriction G D' M act n
                     (group_cohomology_conjugation G (group_carrier G) M act n
                       g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring) (M:B group#(A->B->B),M) ((act:K->B->B) g)`
  ASSUME_TAC
  THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN `!s:K. s IN D' ==> s IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (G,G)
      (\s. group_mul G (group_inv G g) (group_mul G s (g:K)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN GROUP_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (subgroup_generated G D',subgroup_generated G D)
      (\s. group_mul G (group_inv G g) (group_mul G s (g:K)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ;
                 GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET;
                 FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g' y. g' IN group_carrier G /\
           y IN group_carrier(FST(M:B group#(A->B->B)))
           ==> act g (act (group_mul G (group_inv G g) (group_mul G g' g)) y) =
               (act:K->B->B) g' (act g y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G g) (group_mul G g' g) IN group_carrier G /\
      group_mul G g (group_mul G (group_inv G g) (group_mul G g' g)) =
      group_mul G g' (g:K)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN GROUP_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `g:K`;
                   `group_mul G (group_inv G g) (group_mul G g' g):K`; `y:B`]
                  GROUP_MODULE_ACTION_MUL) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `g':K`; `g:K`; `y:B`]
                  GROUP_MODULE_ACTION_MUL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `subgroup_generated G (D':K->bool)`;
      `subgroup_generated G (D:K->bool)`; `M:B group#(A->B->B)`;
      `act:K->B->B`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `\s. group_mul G (group_inv G g) (group_mul G s (g:K))`;
      `(act:K->B->B) g`; `n:num`]
     GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      SIMP_TAC[]];
    X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC] THEN
  REWRITE_TAC[group_cohomology_restriction; group_cohomology_conjugation;
              SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `subgroup_generated G (D':K->bool)`; `M:B group#(A->B->B)`;
    `act:K->B->B`;
    `\s. group_mul G (group_inv G g) (group_mul G s (g:K))`;
    `(act:K->B->B) g`; `\x:K. x`; `\x:B. x`;
    `n:num`; `x:((num->K)->B)->bool`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; GROUP_HOMOMORPHISM_ID;
                 GROUP_HOMOMORPHISM_INCLUSION; MODULE_HOMOMORPHISM_ID];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
    `subgroup_generated G (D:K->bool)`; `M:B group#(A->B->B)`;
    `act:K->B->B`;
    `subgroup_generated G (D':K->bool)`; `M:B group#(A->B->B)`;
    `act:K->B->B`; `\x:K. x`; `\x:B. x`;
    `\s. group_mul G (group_inv G g) (group_mul G s (g:K))`;
    `(act:K->B->B) g`; `n:num`; `x:((num->K)->B)->bool`]
   GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; GROUP_HOMOMORPHISM_ID;
                 GROUP_HOMOMORPHISM_INCLUSION; MODULE_HOMOMORPHISM_ID] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[o_DEF]);;

(* In degree 1, g f(g^-1 x g) - f(x) = x f(g) - f(g).                        *)
let GROUP_COCYCLES_1_CONJUGATE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) f g x.
        group_module r G M act /\ f IN group_cocycles G M act 1 /\
        g IN group_carrier G /\ x IN group_carrier G
        ==> group_div (FST M)
             (act g (f(\i:num. group_mul G (group_inv G g)
                                           (group_mul G x g))))
             (f(\i. x)) =
            group_div (FST M) (act x (f(\i. g))) (f(\i. g))`,
  let lemma = prove
   (`!G a b c d:A.
          abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
          c IN group_carrier G /\ d IN group_carrier G /\
          group_mul G a b = group_mul G c d
          ==> group_mul G b (group_inv G c) = group_mul G d (group_inv G a)`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `G:A group` GROUP_MUL_RCANCEL_IMP) THEN
    EXISTS_TAC `group_mul G c a:A` THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    SUBGOAL_THEN
     `group_mul G b a = group_mul G a (b:A) /\
      group_mul G c a = group_mul G a (c:A) /\
      group_mul G d c = group_mul G c (d:A)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[abelian_group]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `group_mul G b (a:A)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(GROUP_RULE
       `group_mul G (group_mul G b (group_inv G c)) (group_mul G c a) =
        group_mul G b (a:A)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN TRANS_TAC EQ_TRANS `group_mul G d (c:A)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC(GROUP_RULE
       `group_mul G (group_mul G d (group_inv G a)) (group_mul G a c) =
        group_mul G d (c:A)`) THEN
      ASM_REWRITE_TAC[]]) in
  REWRITE_TAC[group_div] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G g) (group_mul G x g) IN group_carrier(G:K group)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `f:(num->K)->B`] GROUP_COCYCLES_1_CROSSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    MP_TAC(SPECL [`g:K`; `group_mul G (group_inv G g) (group_mul G x g):K`]
                 th) THEN
    MP_TAC(SPECL [`x:K`; `g:K`] th))) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  REPEAT DISCH_TAC THEN MATCH_MP_TAC lemma THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    rator(lhs(concl th)) = `f:(num->K)->B`))) THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(GROUP_RULE
   `group_mul G g (group_mul G (group_inv G g) (group_mul G x g)) =
    group_mul G x (g:K)`) THEN
  ASM_REWRITE_TAC[]);;

(* In degree 2, with the 1-cochain b(x) = c(g,g^-1 x g) - c(x,g):            *)
(* g c(g^-1 x g,g^-1 y g) - c(x,y) = x b(y) - b(x y) + b(x).                 *)
let GROUP_COCYCLES_2_CONJUGATE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) c g x y.
        group_module r G M act /\ c IN group_cocycles G M act 2 /\
        g IN group_carrier G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul (FST M)
             (act g (c(\i:num. if i = 0
                               then group_mul G (group_inv G g)
                                              (group_mul G x g)
                               else group_mul G (group_inv G g)
                                              (group_mul G y g))))
             (group_inv (FST M) (c(\i. if i = 0 then x else y))) =
            group_mul (FST M)
             (act x (group_mul (FST M)
               (c(\i. if i = 0 then g
                      else group_mul G (group_inv G g) (group_mul G y g)))
               (group_inv (FST M) (c(\i. if i = 0 then y else g)))))
             (group_mul (FST M)
               (group_inv (FST M)
                 (group_mul (FST M)
                   (c(\i. if i = 0 then g
                          else group_mul G (group_inv G g)
                                 (group_mul G (group_mul G x y) g)))
                   (group_inv (FST M)
                     (c(\i. if i = 0 then group_mul G x y else g)))))
               (group_mul (FST M)
                 (c(\i. if i = 0 then g
                        else group_mul G (group_inv G g) (group_mul G x g)))
                 (group_inv (FST M) (c(\i. if i = 0 then x else g)))))`,
  let lemma = prove
   (`!G A B X1 X2 Y1 Y2 Z1 Z2 P Q:A.
          abelian_group G /\
          A IN group_carrier G /\ B IN group_carrier G /\
          X1 IN group_carrier G /\ X2 IN group_carrier G /\
          Y1 IN group_carrier G /\ Y2 IN group_carrier G /\
          Z1 IN group_carrier G /\ Z2 IN group_carrier G /\
          P IN group_carrier G /\ Q IN group_carrier G /\
          group_mul G A Y1 = group_mul G P Z1 /\
          group_mul G X1 Q = group_mul G P Z2 /\
          group_mul G X2 Q = group_mul G Y2 B
          ==> group_mul G A (group_inv G B) =
              group_mul G (group_mul G X1 (group_inv G X2))
               (group_mul G (group_inv G (group_mul G Y1 (group_inv G Y2)))
                            (group_mul G Z1 (group_inv G Z2)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `A = group_mul G (group_mul G P Z1) (group_inv G Y1) /\
      P = group_mul G (group_mul G X1 Q) (group_inv G Z2) /\
      B = group_mul G (group_inv G Y2) (group_mul G X2 (Q:A))`
    (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th =
          `group_mul G X2 Q = group_mul G Y2 (B:A)`)) THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
          `group_mul G A Y1 = group_mul G P (Z1:A)`)) THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID;
                     GROUP_INV];
        FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> concl th =
          `group_mul G X1 Q = group_mul G P (Z2:A)`)) THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID;
                     GROUP_INV];
        FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> concl th =
          `group_mul G X2 Q = group_mul G Y2 (B:A)`)) THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                     GROUP_INV]];
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    SUBGOAL_THEN `(group_mul G (group_inv G Z2) (group_mul G Z1 (group_inv G
        (Y1:A)))) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_mul G X1
       (group_mul G
         (group_mul G Q (group_mul G (group_inv G Z2)
           (group_mul G Z1 (group_inv G (Y1:A)))))
         (group_mul G (group_inv G Q) (group_mul G (group_inv G X2) (Y2:A))))`
             THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(GROUP_RULE
       `group_mul G (group_mul G (group_mul G (group_mul G (group_mul G X1 Q)
          (group_inv G Z2)) Z1) (group_inv G Y1))
         (group_inv G (group_mul G (group_inv G Y2) (group_mul G X2 Q))) =
        group_mul G X1
         (group_mul G (group_mul G Q (group_mul G (group_inv G Z2)
            (group_mul G Z1 (group_inv G Y1))))
           (group_mul G (group_inv G Q)
             (group_mul G (group_inv G X2) (Y2:A))))`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G Q (group_mul G (group_inv G Z2) (group_mul G Z1
        (group_inv G (Y1:A)))) = group_mul G (group_mul G (group_inv G Z2)
        (group_mul G Z1 (group_inv G (Y1:A)))) (Q:A)` SUBST1_TAC THENL
     [ASM_MESON_TAC[abelian_group]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_mul G X1 (group_mul G (group_mul G (group_inv G Z2) (group_mul G Z1
         (group_inv G (Y1:A)))) (group_mul G (group_inv G X2) (Y2:A)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(GROUP_RULE
       `group_mul G X1 (group_mul G (group_mul G (group_mul G (group_inv G Z2)
           (group_mul G Z1 (group_inv G (Y1:A)))) Q)
         (group_mul G (group_inv G Q) (group_mul G (group_inv G X2) Y2))) =
        group_mul G X1 (group_mul G (group_mul G (group_inv G Z2)
            (group_mul G Z1 (group_inv G (Y1:A))))
          (group_mul G (group_inv G X2) (Y2:A)))`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC] o
      check (fun th -> concl th = `abelian_group (G:A group)`)) THEN
    ASM (CONV_TAC o GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 12)
     [GROUP_MUL; GROUP_INV]) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `c:(num->K)->B`] GROUP_COCYCLES_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP GROUP_COCHAINS_2_VALUE) ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G g) (group_mul G x g) IN group_carrier G /\
    group_mul G (group_inv G g) (group_mul G y g) IN group_carrier G /\
    group_mul G (group_inv G g) (group_mul G (group_mul G x y) g) IN
    group_carrier G /\
    group_mul G x g IN group_carrier G /\
    group_mul G y g IN group_carrier G /\
    group_mul G x y IN group_carrier (G:K group)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G (group_inv G g) (group_mul G x g))
                (group_mul G (group_inv G g) (group_mul G y g)) =
    group_mul G (group_inv G g) (group_mul G (group_mul G x y) g) /\
    group_mul G g (group_mul G (group_inv G g) (group_mul G x g)) =
    group_mul G x g /\
    group_mul G g (group_mul G (group_inv G g) (group_mul G y g)) =
    group_mul G y (g:K)`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN GROUP_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`x:K`; `y:K`; `g:K`] th) THEN
    MP_TAC(SPECL [`x:K`; `g:K`;
                  `group_mul G (group_inv G g) (group_mul G y g):K`] th) THEN
    MP_TAC(SPECL [`g:K`;
                  `group_mul G (group_inv G g) (group_mul G x g):K`;
                  `group_mul G (group_inv G g) (group_mul G y g):K`] th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL] THEN
  MATCH_MP_TAC lemma THEN
  MAP_EVERY EXISTS_TAC
   [`(c:(num->K)->B) (\i. if i = 0 then group_mul G x g
                          else group_mul G (group_inv G g) (group_mul G y g))`;
    `(c:(num->K)->B) (\i. if i = 0 then x else group_mul G y g)`] THEN
  ASM_SIMP_TAC[]);;

let GROUP_CONJUGATION_COMPATIBLE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) g.
        group_module r G M act /\ g IN group_carrier G
        ==> group_homomorphism (G,G)
              (\x. group_mul G (group_inv G g) (group_mul G x g)) /\
            module_homomorphism r (M,M) (act g) /\
            (!h x. h IN group_carrier G /\ x IN group_carrier(FST M)
                   ==> act g (act (group_mul G (group_inv G g)
                                              (group_mul G h g)) x) =
                       act h (act g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(GROUP_RULE
     `group_mul G (group_inv G g) (group_mul G (group_mul G x y) g) =
      group_mul G (group_mul G (group_inv G g) (group_mul G x g))
                  (group_mul G (group_inv G g) (group_mul G (y:K) g))`) THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[group_module];
    MAP_EVERY X_GEN_TAC [`h:K`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G g) (group_mul G h g):K IN group_carrier G`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(act:K->B->B)
       (group_mul G g (group_mul G (group_inv G g) (group_mul G h g))) x` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G g (group_mul G (group_inv G g) (group_mul G h g)) =
      group_mul G (h:K) g`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(GROUP_RULE
       `group_mul G g (group_mul G (group_inv G g) (group_mul G h g)) =
        group_mul G (h:K) g`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

let GROUP_COMPATIBLE_COHOMOLOGY_MAP_CONJUGATION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n g x.
        group_module r G M act /\ g IN group_carrier G /\
        x IN group_carrier(FST(group_cohomology G M act n))
        ==> group_compatible_cohomology_map G M act n
              (\x. group_mul G (group_inv G g) (group_mul G x g))
              (act g) x = x`,
  let lemma1 = prove
   (`!r G (M:B group#(A->B->B)) (act:K->B->B) g x.
          group_module r G M act /\ g IN group_carrier G /\
          x IN group_carrier(FST(group_cohomology G M act 0))
          ==> group_compatible_cohomology_map G M act 0
                (\x. group_mul G (group_inv G g) (group_mul G x g))
                (act g) x = x`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `g:K`] GROUP_CONJUGATION_COMPATIBLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP CARRIER_GROUP_COHOMOLOGY th; IN_ELIM_THM;
                  MATCH_MP GROUP_COCYCLES_0 th]) THEN
    REWRITE_TAC[LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:(num->K)->B`; `m:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `G:K group`; `M:B group#(A->B->B)`;
      `act:K->B->B`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `\x:K. group_mul G (group_inv G g) (group_mul G x g)`;
      `(act:K->B->B) g`; `0`] GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `\t:num->K. (m:B)` o CONJUNCT2) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_COCYCLES_0 th]) THEN
      EXISTS_TAC `m:B` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[group_compatible_cochain_map; GROUP_TUPLES_0;
                RESTRICTION_UNIV] THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    UNDISCH_TAC `(m:B) IN group_invariants (G:K group) (M:B group#(A->B->B))
                           (act:K->B->B)` THEN
    REWRITE_TAC[group_invariants; IN_ELIM_THM] THEN ASM_MESON_TAC[]) in
  let lemma2 = prove
   (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B)
       (act':K->C->C) j n g.
          group_module r G M act /\ group_module r G N act' /\
          group_module_homomorphism r G (M,N) (act,act') j /\
          module_isomorphism r (M,N) j /\ g IN group_carrier G /\
          (!y. y IN group_carrier(FST(group_cohomology G N act' n))
               ==> group_compatible_cohomology_map G N act' n
                     (\x. group_mul G (group_inv G g) (group_mul G x g))
                     (act' g) y = y)
          ==> !x. x IN group_carrier(FST(group_cohomology G M act n))
                  ==> group_compatible_cohomology_map G M act n
                        (\x. group_mul G (group_inv G g) (group_mul G x g))
                        (act g) x = x`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
      LABEL_TAC "fix" (last(CONJUNCTS th))) THEN
    X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `g:K`] GROUP_CONJUGATION_COMPATIBLE) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                   `act':K->C->C`; `g:K`] GROUP_CONJUGATION_COMPATIBLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [group_module_homomorphism]) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `G:K group`; `M:B group#(A->B->B)`;
      `act:K->B->B`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `\x:K. group_mul G (group_inv G g) (group_mul G x g)`;
      `(act:K->B->B) g`; `n:num`] GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((num->K)->B)->bool` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `N:C group#(A->C->C)`; `act':K->C->C`;
                   `j:B->C`; `n:num`]
           MODULE_ISOMORPHISM_GROUP_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM) THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM th) THEN
      MP_TAC(MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM th)) THEN
    REWRITE_TAC[group_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_cohomology_map G (N:C group#(A->C->C)) (act':K->C->C) n (j:B->C)
        (x:((num->K)->B)->bool) IN
      group_carrier(FST(group_cohomology G N act' n))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "fix" (MP_TAC o SPEC
     `group_cohomology_map G (N:C group#(A->C->C)) (act':K->C->C) n (j:B->C)
        (x:((num->K)->B)->bool)`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    REWRITE_TAC[GROUP_COHOMOLOGY_MAP_AS_COMPATIBLE] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `G:K group`; `N:C group#(A->C->C)`; `act':K->C->C`;
      `\x:K. group_mul G (group_inv G g) (group_mul G x g)`;
      `(act:K->B->B) g`; `\x:K. x`; `j:B->C`; `n:num`;
      `x:((num->K)->B)->bool`]
     GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
      `G:K group`; `N:C group#(A->C->C)`; `act':K->C->C`;
      `G:K group`; `N:C group#(A->C->C)`; `act':K->C->C`;
      `\x:K. x`; `j:B->C`;
      `\x:K. group_mul G (group_inv G g) (group_mul G x g)`;
      `(act':K->C->C) g`; `n:num`; `x:((num->K)->B)->bool`]
     GROUP_COMPATIBLE_COHOMOLOGY_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`] THEN
    ASM_SIMP_TAC[]) in
  let lemma3 = prove
   (`!r G (M:B group#(A->B->B)) (act:K->B->B) n g.
          group_module r G M act /\ g IN group_carrier G /\
          (!y. y IN group_carrier(FST(group_cohomology G
                      (group_dimension_shift G M act)
                      (group_dimension_shift_action G M act) n))
               ==> group_compatible_cohomology_map G
                     (group_dimension_shift G M act)
                     (group_dimension_shift_action G M act) n
                     (\x. group_mul G (group_inv G g) (group_mul G x g))
                     (group_dimension_shift_action G M act g) y = y)
          ==> !x. x IN group_carrier(FST(group_cohomology G M act (SUC n)))
                  ==> group_compatible_cohomology_map G M act (SUC n)
                        (\x. group_mul G (group_inv G g) (group_mul G x g))
                        (act g) x = x`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
    X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`] GROUP_DIMENSION_SHIFT) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`] GROUP_DIMENSION_SHIFT_SHORT_EXACT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN
    REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((num->K)->B)->bool` o
               GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:((num->K)->(K->B)->bool)->bool`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `g:K`] GROUP_CONJUGATION_COMPATIBLE) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`;
      `group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)`;
      `group_coinduced_action G:K->(K->B)->(K->B)`; `g:K`]
     GROUP_CONJUGATION_COMPATIBLE) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`;
      `group_dimension_shift G (M:B group#(A->B->B)) (act:K->B->B)`;
      `group_dimension_shift_action G (M:B group#(A->B->B)) (act:K->B->B)`;
      `g:K`] GROUP_CONJUGATION_COMPATIBLE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [group_module_homomorphism])) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `G:K group`;
      `M:B group#(A->B->B)`; `act:K->B->B`;
      `group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)`;
      `group_coinduced_action G:K->(K->B)->(K->B)`;
      `group_dimension_shift G (M:B group#(A->B->B)) (act:K->B->B)`;
      `group_dimension_shift_action G (M:B group#(A->B->B)) (act:K->B->B)`;
      `M:B group#(A->B->B)`; `act:K->B->B`;
      `group_coinduced G {group_id G} (M:B group#(A->B->B)) (\g:K x:B. x)`;
      `group_coinduced_action G:K->(K->B)->(K->B)`;
      `group_dimension_shift G (M:B group#(A->B->B)) (act:K->B->B)`;
      `group_dimension_shift_action G (M:B group#(A->B->B)) (act:K->B->B)`;
      `group_coinduced_embedding G (act:K->B->B)`;
      `group_dimension_shift_projection G (M:B group#(A->B->B))
                                        (act:K->B->B)`;
      `group_coinduced_embedding G (act:K->B->B)`;
      `group_dimension_shift_projection G (M:B group#(A->B->B))
                                        (act:K->B->B)`;
      `\x:K. group_mul G (group_inv G g) (group_mul G x g)`;
      `(act:K->B->B) g`;
      `group_coinduced_action G (g:K):(K->B)->(K->B)`;
      `group_dimension_shift_action G (M:B group#(A->B->B)) (act:K->B->B) g`;
      `n:num`; `y:((num->K)->(K->B)->bool)->bool`]
     NATURALITY_GROUP_CONNECTING_MAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[group_module_homomorphism] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "ih" (fun th ->
      FIRST_ASSUM(fun m ->
        if free_in `y:((num->K)->(K->B)->bool)->bool` (concl m)
        then SUBST1_TAC(MATCH_MP th m) else NO_TAC)) THEN
    DISCH_THEN(ACCEPT_TAC o SYM)) in
  let lemma4 = prove
   (`!r (G:K group) n g (i:(K->B)->B).
          (!f h. i f = i h ==> f = h) /\ g IN group_carrier G /\
          (!(M:B group#(A->B->B)) act.
              group_module r G M act
              ==> !x. x IN group_carrier(FST(group_cohomology G M act n))
                      ==> group_compatible_cohomology_map G M act n
                            (\x. group_mul G (group_inv G g) (group_mul G x g))
                            (act g) x = x)
          ==> !(M:B group#(A->B->B)) act.
                  group_module r G M act
                  ==> !x. x IN group_carrier
                                (FST(group_cohomology G M act (SUC n)))
                          ==> group_compatible_cohomology_map G M act (SUC n)
                                (\x. group_mul G (group_inv G g)
                                                 (group_mul G x g))
                                (act g) x = x`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
    MAP_EVERY X_GEN_TAC [`M:B group#(A->B->B)`; `act:K->B->B`] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC lemma3 THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`] GROUP_DIMENSION_SHIFT_SHORT_EXACT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `i:(K->B)->B`]
          GROUP_DIMENSION_SHIFT_ISOMORPHIC_COPY) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`M2:B group#(A->B->B)`; `c:K->B->B`; `j:((K->B)->bool)->B`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:(K->B)->bool`,`:B`; `:B`,`:C`]
                  lemma2) THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M2:B group#(A->B->B)`; `c:K->B->B`;
      `j:((K->B)->bool)->B`] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SPEC_TAC(`x:((num->K)->B)->bool`,`x:((num->K)->B)->bool`) THEN
  SUBGOAL_THEN
   `!n (M':((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))) act'.
        group_module (r:A ring) (G:K group) M' act'
        ==> !x. x IN group_carrier(FST(group_cohomology G M' act' n))
                ==> group_compatible_cohomology_map G M' act' n
                      (\x. group_mul G (group_inv G g) (group_mul G x g))
                      (act' g) x = x`
  (LABEL_TAC "stable") THENL
   [INDUCT_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma1 THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`r:A ring`; `G:K group`; `n:num`; `g:K`;
        `\(f:K->(num->K)->B) (s:num->K). f (s 0) (\k. s(SUC k))`]
       lemma4) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN DISCH_TAC THEN
      MAP_EVERY X_GEN_TAC [`a:K`; `t:num->K`] THEN
      FIRST_X_ASSUM(MP_TAC o
        SPEC `\k. if k = 0 then a else (t:num->K)(k - 1)`) THEN
      REWRITE_TAC[NOT_SUC; SUC_SUB1; ETA_AX]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `\(x:B) (s:num->K). x`]
        GROUP_MODULE_ISOMORPHIC_COPY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`M0:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))`;
    `c:K->((num->K)->B)->((num->K)->B)`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:(num->K)->B`,`:C`] lemma2) THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `M0:((num->K)->B) group#(A->((num->K)->B)->((num->K)->B))`;
    `c:K->((num->K)->B)->((num->K)->B)`; `\(x:B) (s:num->K). x`] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "stable" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let GROUP_COHOMOLOGY_CONJUGATION_NORMAL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N n g x.
        group_module r G M act /\ N normal_subgroup_of G /\ g IN N /\
        x IN group_carrier
              (FST(group_cohomology (subgroup_generated G N) M act n))
        ==> group_cohomology_conjugation G N M act n g x = x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  REWRITE_TAC[group_cohomology_conjugation] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (N:K->bool)`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `n:num`; `g:K`;
                 `x:((num->K)->B)->bool`]
        GROUP_COMPATIBLE_COHOMOLOGY_MAP_CONJUGATION) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED]);;

let GROUP_COHOMOLOGY_RESTRICTION_INVARIANT = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N n x.
        group_module r G M act /\ N normal_subgroup_of G /\
        x IN group_carrier(FST(group_cohomology G M act n))
        ==> group_cohomology_restriction G N M act n x IN
            group_invariants G
             (group_cohomology (subgroup_generated G N) M act n)
             (group_cohomology_conjugation G N M act n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  REWRITE_TAC[group_invariants; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `N:K->bool`; `n:num`]
          GROUP_COHOMOLOGY_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
               CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `N:K->bool`; `N:K->bool`; `g:K`; `n:num`]
          GROUP_COHOMOLOGY_RESTRICTION_CONJUGATION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC IN_NORMAL_SUBGROUP_CONJUGATE_INV THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((num->K)->B)->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[group_cohomology_conjugation;
                SUBGROUP_GENERATED_GROUP_CARRIER] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC GROUP_COMPATIBLE_COHOMOLOGY_MAP_CONJUGATION THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]]);;

let GROUP_MODULE_COHOMOLOGY_QUOTIENT = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N n.
        group_module r G M act /\ N normal_subgroup_of G
        ==> group_module r (quotient_group G N)
             (group_cohomology (subgroup_generated G N) M act n)
             (group_quotient_action
               (group_cohomology_conjugation G N M act n)) /\
            group_invariants (quotient_group G N)
             (group_cohomology (subgroup_generated G N) M act n)
             (group_quotient_action
               (group_cohomology_conjugation G N M act n)) =
            group_invariants G
             (group_cohomology (subgroup_generated G N) M act n)
             (group_cohomology_conjugation G N M act n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_MODULE_QUOTIENT_GROUP_TRIVIAL THEN
  ASM_SIMP_TAC[GROUP_MODULE_COHOMOLOGY_CONJUGATION] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_COHOMOLOGY_CONJUGATION_NORMAL THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]);;
