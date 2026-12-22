(* ========================================================================= *)
(* Noether normalization, Zariski's lemma and the Nullstellensatz.           *)
(*                                                                           *)
(*   ring_variety k s j             V(j), the points of k^s at which all     *)
(*                                  polynomials of j vanish                  *)
(*   ring_vanishing_ideal k s pts   I(pts), the polynomials of poly_ring k s *)
(*                                  that vanish at all points of pts         *)
(*                                                                           *)
(* The points of k^s are the members of                                      *)
(* cartesian_product s (\v. ring_carrier k).                                 *)
(*                                                                           *)
(* Main results: Noether normalization, by Nagata's argument, over any field *)
(* (NOETHER_NORMALIZATION); Zariski's lemma: a field that is an algebra of   *)
(* finite type over a field k is finite over k (ZARISKI_LEMMA); in an        *)
(* algebra of finite type over a field the radical of a proper ideal is the  *)
(* intersection of the maximal ideals containing it                          *)
(* (RADICAL_EQ_INTERS_MAXIMAL_IDEALS_FINITE_TYPE); for an algebraically      *)
(* closed field k and a finite set s of variables, every maximal ideal of    *)
(* poly_ring k s is the ideal of a point (WEAK_NULLSTELLENSATZ_POINT), and   *)
(* I(V(j)) is the radical of j (STRONG_NULLSTELLENSATZ).                     *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/integral_extensions.ml";;

(* ------------------------------------------------------------------------- *)
(* Nagata's trick. Let f be a nonzero polynomial over a field k with         *)
(* f(x_1,...,x_n) = 0, and let e exceed every exponent in f. Put             *)
(* z_i = x_i - x_1^(e^(i-1)). Then x_1 is integral over k[z_2,...,z_n]. The  *)
(* weights e^(i-1) separate the monomials of f, so after the substitution    *)
(* x_i = z_i + T^(e^(i-1)), f becomes a monic polynomial in T up to a unit.  *)
(* ------------------------------------------------------------------------- *)

let NAGATA_INTEGRAL_ELEMENT = prove
 (`!(k:A ring) (s:B ring) h (x:num->B) n e f.
        field k /\ ring_homomorphism(k,s) h /\
        1 <= n /\ (!i. i IN 1..n ==> x i IN ring_carrier s) /\
        f IN ring_carrier(poly_ring k (1..n)) /\
        ~(f = ring_0(poly_ring k (1..n))) /\
        poly_extend (k,s) h x f = ring_0 s /\
        (!m i. ~(f m = ring_0 k) ==> m i < e)
        ==> integral_element
             (subring_generated s
               (IMAGE (\i. ring_sub s (x i) (ring_pow s (x 1) (e EXP (i - 1))))
                      (2..n) UNION
                IMAGE h (ring_carrier k)),s) I (x 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `trivial_ring(s:B ring)` THENL
   [REWRITE_TAC[integral_element] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_NUMSEG; LE_REFL];
      ALL_TAC] THEN
    EXISTS_TAC
     `ring_1(poly_ring
        (subring_generated s
          (IMAGE (\i. ring_sub s ((x:num->B) i)
                                 (ring_pow s (x 1) (e EXP (i - 1))))
                 (2..n) UNION
           IMAGE (h:A->B) (ring_carrier k))) (:1))` THEN
    REWRITE_TAC[RING_1] THEN REWRITE_TAC[POLY_RING; MONIC_POLY_1] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [trivial_ring]) THEN
    MATCH_MP_TAC(SET_RULE `(x:B) IN s ==> s = {a} ==> x = a`) THEN
    REWRITE_TAC[POLY_EXTEND];
    ALL_TAC] THEN
  ABBREV_TAC
   `z = \i. ring_sub s ((x:num->B) i) (ring_pow s (x 1) (e EXP (i - 1)))` THEN
  ABBREV_TAC
   `t = subring_generated s
         (IMAGE (z:num->B) (2..n) UNION IMAGE (h:A->B) (ring_carrier k))` THEN
  SUBGOAL_THEN `(1:num) IN 1..n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_NUMSEG; LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN 1..n ==> (z:num->B) i IN ring_carrier s`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_SUB; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN 1..n ==> (z:num->B) i IN ring_carrier t`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i = 1` THENL
     [EXPAND_TAC "z" THEN
      ASM_SIMP_TAC[SUB_REFL; EXP; RING_POW_1; RING_SUB_REFL] THEN
      EXPAND_TAC "t" THEN SMT_TAC[RING_0; SUBRING_GENERATED];
      EXPAND_TAC "t" THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_UNION] THEN DISJ1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      REWRITE_TAC[IN_NUMSEG] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier t`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN EXPAND_TAC "t" THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; IN_UNION; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,t) (h:A->B)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 t:B = ring_0 t)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[GSYM TRIVIAL_RING_10];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(t,s) (I:B->B)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  (* The support of f and the maximal weight monomial *)
  SUBGOAL_THEN
   `!m. ~((f:(num->num)->A) m = ring_0 k)
        ==> FINITE(monomial_vars m) /\ monomial_vars m SUBSET 1..n`
  (LABEL_TAC "supp") THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_POLY_RING_CARRIER] o
     check (is_binary "IN" o concl)) THEN
    REWRITE_TAC[ring_polynomial; ring_powerseries; poly_vars; INFINITE] THEN
    REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {m | ~((f:(num->num)->A) m = ring_0 k)} /\
    (!m. f m IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(f:(num->num)->A) IN ring_carrier(poly_ring k (1..n))` THEN
    SIMP_TAC[IN_POLY_RING_CARRIER; ring_polynomial; ring_powerseries];
    ALL_TAC] THEN
  SUBGOAL_THEN `?m. ~((f:(num->num)->A) m = ring_0 k)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(f = ring_0(poly_ring k (1..n)):(num->num)->A)` THEN
    REWRITE_TAC[POLY_RING_CLAUSES; poly_0; poly_const; FUN_EQ_THM] THEN
    REWRITE_TAC[COND_ID] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a. ~((f:(num->num)->A) a = ring_0 k) /\
        !m. ~(f m = ring_0 k)
            ==> nsum(1..n) (\i. e EXP (i - 1) * m i) <=
                nsum(1..n) (\i. e EXP (i - 1) * a i)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC
     `IMAGE (\m. nsum(1..n) (\i. e EXP (i - 1) * m i))
            {m | ~((f:(num->num)->A) m = ring_0 k)}` num_FINITE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
    MP_TAC(ISPEC
     `\W. ?m. ~((f:(num->num)->A) m = ring_0 k) /\
              W = nsum(1..n) (\i. e EXP (i - 1) * m i)` num_MAX) THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(e = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LT; NOT_LT; LE_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ~((f:(num->num)->A) m = ring_0 k) /\ ~(m = a)
        ==> nsum(1..n) (\i. e EXP (i - 1) * m i) <
            nsum(1..n) (\i. e EXP (i - 1) * a i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:num->num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LT_LE] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(m:num->num = a)` THEN REWRITE_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `i IN 1..n` THENL
     [MP_TAC(SPECL [`e:num`; `n:num`; `m:num->num`; `a:num->num`]
        NSUM_DIGITS_UNIQUE) THEN
      ASM_SIMP_TAC[];
      SUBGOAL_THEN
       `~(i IN monomial_vars(m:num->num)) /\ ~(i IN monomial_vars a)`
      MP_TAC THENL
       [ASM SET_TAC[]; REWRITE_TAC[monomial_vars; IN_ELIM_THM]] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  (* Normalize the coefficient of the top monomial *)
  SUBGOAL_THEN `(f:(num->num)->A) a IN ring_carrier k /\
                ring_inv k (f a) IN ring_carrier k /\
                ~(ring_inv k (f a) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?g. g IN ring_carrier(poly_ring k (1..n)) /\
        (!m. g m = ring_mul k (ring_inv k ((f:(num->num)->A) a)) (f m)) /\
        poly_extend (k:A ring,s:B ring) h (x:num->B) g = ring_0 s`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `ring_mul (poly_ring k (1..n))
        (poly_const k (ring_inv k ((f:(num->num)->A) a))) f` THEN
    ASM_SIMP_TAC[RING_MUL; POLY_CONST] THEN CONJ_TAC THENL
     [REWRITE_TAC[POLY_RING_CLAUSES] THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_inv k ((f:(num->num)->A) a)`;
                     `f:(num->num)->A`] POLY_MUL_CONST) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[IN_POLY_RING_CARRIER]; SIMP_TAC[]];
      MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `1..n`; `h:A->B`; `x:num->B`]
        RING_HOMOMORPHISM_POLY_EXTEND) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_MUL th) o lhand o snd)) THEN
      ASM_SIMP_TAC[POLY_CONST] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; POLY_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. (g:(num->num)->A) m = ring_0 k <=> f m = ring_0 k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:(num->num)->A) a = ring_1 k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_LINV]; ALL_TAC] THEN
  (* The substitution *)
  ABBREV_TAC
   `Y = \i. poly_add t (poly_pow t (poly_var t one) (e EXP (i - 1)))
                       (poly_const t ((z:num->B) i))` THEN
  SUBGOAL_THEN
   `!i. i IN 1..n
        ==> (Y:num->(1->num)->B) i IN ring_carrier(poly_ring t (:1)) /\
            monic t (Y i) /\ poly_deg t (Y i) = e EXP (i - 1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "Y" THEN
    REWRITE_TAC[IN_POLY_RING_CARRIER; SUBSET_UNIV] THEN
    MP_TAC(ISPECL
     [`t:B ring`; `poly_pow t (poly_var t one) (e EXP (i - 1)):(1->num)->B`;
      `poly_const t ((z:num->B) i):(1->num)->B`] MONIC_POLY_ADD_LOWER) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR; MONIC_POLY_POW;
                 MONIC_POLY_VAR; RING_POLYNOMIAL_CONST; POLY_DEG_VAR_POW;
                 COEFF_POLY_CONST; RING_POLYNOMIAL_ADD] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `d:num` THEN
    ASM_CASES_TAC `d = 0` THEN ASM_REWRITE_TAC[LE; EXP_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ~((f:(num->num)->A) m = ring_0 k)
        ==> nsum (monomial_vars m)
             (\i. m i * poly_deg t ((Y:num->(1->num)->B) i)) =
            nsum(1..n) (\i. e EXP (i - 1) * m i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN
    USE_THEN "supp" (MP_TAC o SPEC `m:num->num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    TRANS_TAC EQ_TRANS `nsum (monomial_vars m) (\i. e EXP (i - 1) * m i)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN ASM_SMT_TAC[SUBSET; MULT_SYM];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC NSUM_SUPERSET THEN
      ASM_REWRITE_TAC[monomial_vars; IN_ELIM_THM] THEN
      SIMP_TAC[MULT_CLAUSES]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `t:B ring`; `h:A->B`; `Y:num->(1->num)->B`; `1..n`;
    `g:(num->num)->A`; `a:num->num`] MONIC_POLY_EXTEND_WEIGHT) THEN
  ASM_SIMP_TAC[TRIVIAL_RING_10] THEN STRIP_TAC THEN
  (* Evaluate at x 1 *)
  ABBREV_TAC `ev = poly_extend (t,s) (I:B->B) (\v:1. x 1)` THEN
  SUBGOAL_THEN `ring_homomorphism(poly_ring t (:1),s) (ev:((1->num)->B)->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ev" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,poly_ring t (:1)) (poly_const t o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `t:B ring` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[integral_element] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `poly_extend (k,poly_ring t (:1)) (poly_const t o h)
      (Y:num->(1->num)->B) (g:(num->num)->A)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring k (1..n):((num->num)->A)ring` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `poly_ring t (:1):((1->num)->B)ring`; `s:B ring`;
    `(poly_const t o (h:A->B)):A->(1->num)->B`; `1..n`; `Y:num->(1->num)->B`;
    `ev:((1->num)->B)->B`; `g:(num->num)->A`]
   (INST_TYPE [`:num`,`:V`] POLY_EXTEND_HOMOMORPHIC_IMAGE)) THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `poly_extend (k:A ring,s:B ring) (h:A->B) (x:num->B) (g:(num->num)->A)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `1..n` THEN
  ASM_REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN EXPAND_TAC "ev" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_CONST o lhand o snd) THEN
    ASM_SIMP_TAC[I_THM];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "ev" THEN
    EXPAND_TAC "Y" THEN
    ASM_SIMP_TAC[POLY_EXTEND_ADD; RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
                 RING_POLYNOMIAL_CONST; POLY_EXTEND_VARPOW; POLY_EXTEND_CONST;
                 I_THM] THEN
    EXPAND_TAC "z" THEN
    ASM_SIMP_TAC[RING_POW;
                 RING_RULE `ring_add r b (ring_sub r a b) = (a:A)`]]);;

(* ------------------------------------------------------------------------- *)
(* Noether normalization. A k-algebra generated by x_1,...,x_n contains      *)
(* algebraically independent y_1,...,y_d (d <= n) over which it is finite:   *)
(* there is a monomorphism g of k[Y_1,...,Y_d] into the algebra that extends *)
(* the structure map and makes the algebra finite over the polynomial ring.  *)
(* The proof is Nagata's, by induction on n, so k may be any field.          *)
(* ------------------------------------------------------------------------- *)

let NOETHER_NORMALIZATION_SUBRING = prove
 (`!(k:A ring) (s:B ring) h n (x:num->B).
        field k /\ ring_homomorphism(k,s) h /\ ~trivial_ring s /\
        (!i. i IN 1..n ==> x i IN ring_carrier s)
        ==> ?d g. d <= n /\
                  ring_monomorphism
                   (poly_ring k (1..d),
                    subring_generated s
                     (IMAGE x (1..n) UNION IMAGE h (ring_carrier k))) g /\
                  (!c. c IN ring_carrier k ==> g(poly_const k c) = h c) /\
                  finite_algebra
                   (poly_ring k (1..d),
                    subring_generated s
                     (IMAGE x (1..n) UNION IMAGE h (ring_carrier k))) g`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(k,s) (h:A->B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_RING_HOMOMORPHISM_MONOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (x:num->B).
        (!i. i IN 1..n ==> x i IN ring_carrier s) /\
        (!p. p IN ring_carrier(poly_ring (k:A ring) (1..n)) /\
             poly_extend (k,s) (h:A->B) x p = ring_0 s
             ==> p = ring_0(poly_ring k (1..n)))
        ==> ring_monomorphism
             (poly_ring k (1..n),
              subring_generated s
               (IMAGE x (1..n) UNION IMAGE h (ring_carrier k)))
             (poly_extend (k,s) h x) /\
            (!c. c IN ring_carrier k
                 ==> poly_extend (k,s) h x (poly_const k c) = h c) /\
            finite_algebra
             (poly_ring k (1..n),
              subring_generated s
               (IMAGE x (1..n) UNION IMAGE h (ring_carrier k)))
             (poly_extend (k,s) h x)`
  (LABEL_TAC "inj") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_epimorphism
       (poly_ring k (1..n),
        subring_generated s (IMAGE x (1..n) UNION IMAGE h (ring_carrier k)))
       (poly_extend (k,s) (h:A->B) (x:num->B))`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_epimorphism; RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
      ASM_SIMP_TAC[IMAGE_POLY_EXTEND; RING_HOMOMORPHISM_POLY_EXTEND;
                   SUBSET_REFL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_ALGEBRA_EPIMORPHISM; POLY_EXTEND_CONST] THEN
    ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT; CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SMT_TAC[ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t a b:B.
        a IN ring_carrier(subring_generated s t) /\
        b IN ring_carrier(subring_generated s t)
        ==> ring_sub s a b IN ring_carrier(subring_generated s t)`
  ASSUME_TAC THENL
   [MESON_TAC[RING_SUB; RING_SUB_SUBRING_GENERATED]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `x:num->B` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`0`; `poly_extend (k,s) (h:A->B) (x:num->B)`] THEN
    REWRITE_TAC[LE_REFL] THEN REMOVE_THEN "inj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MESON[NUMSEG_EMPTY; ARITH_RULE `0 < 1`] `1..0 = {}`] THEN
    X_GEN_TAC `p:(num->num)->A` THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring`
     (INST_TYPE [`:num`,`:V`] RING_ISOMORPHISM_POLY_RING_TRIVIAL)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM) THEN
    REWRITE_TAC[ring_epimorphism] THEN
    DISCH_THEN(MP_TAC o SYM o CONJUNCT2) THEN
    DISCH_THEN(fun th -> UNDISCH_TAC
     `(p:(num->num)->A) IN ring_carrier(poly_ring k {})` THEN
     REWRITE_TAC[th; IN_IMAGE]) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 SUBST_ALL_TAC
      ASSUME_TAC)) THEN
    REWRITE_TAC[POLY_RING_CLAUSES; poly_0] THEN AP_TERM_TAC THEN
    UNDISCH_TAC
     `poly_extend (k,s) (h:A->B) (x:num->B)
                  (poly_const k (c:A):(num->num)->A) = ring_0 s` THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_ALT];
    ALL_TAC] THEN
  X_GEN_TAC `x:num->B` THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `!p. p IN ring_carrier(poly_ring k (1..SUC n)) /\
        poly_extend (k,s) (h:A->B) (x:num->B) p = ring_0 s
        ==> p = ring_0(poly_ring k (1..SUC n))`
  THENL
   [MAP_EVERY EXISTS_TAC
     [`SUC n`; `poly_extend (k,s) (h:A->B) (x:num->B)`] THEN
    REWRITE_TAC[LE_REFL] THEN REMOVE_THEN "inj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `f:(num->num)->A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `x:num->B`; `SUC n`;
                 `poly_deg k (f:(num->num)->A) + 1`; `f:(num->num)->A`]
    NAGATA_INTEGRAL_ELEMENT) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC n`] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:num->num`; `i:num`] THEN DISCH_TAC THEN
    REWRITE_TAC[ARITH_RULE `a < b + 1 <=> a <= b`] THEN
    SUBGOAL_THEN `ring_polynomial k (f:(num->num)->A)` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_POLY_RING_CARRIER]; ALL_TAC] THEN
    ASM_CASES_TAC `i IN monomial_vars(m:num->num)` THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `monomial_deg(m:num->num)` THEN
      ASM_SIMP_TAC[MONOMIAL_DEG_LE_POLY_DEG] THEN
      MP_TAC(ISPECL [`m:num->num`; `monomial_deg(m:num->num)`;
                     `monomial_vars(m:num->num)`] NSUM_POS_BOUND) THEN
      REWRITE_TAC[GSYM monomial_deg; LE_REFL] THEN
      ANTS_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
      UNDISCH_TAC `ring_polynomial k (f:(num->num)->A)` THEN
      REWRITE_TAC[ring_polynomial; ring_powerseries; INFINITE] THEN
      ASM_SMT_TAC[];
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[monomial_vars; IN_ELIM_THM]) THEN
      ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `e = poly_deg k (f:(num->num)->A) + 1` THEN
  ABBREV_TAC
   `z = \i. ring_sub s ((x:num->B) i) (ring_pow s (x 1) (e EXP (i - 1)))` THEN
  SUBGOAL_THEN `IMAGE (z:num->B) (2..SUC n) = IMAGE (\i. z(i + 1)) (1..n)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `2..SUC n = IMAGE (\i. i + 1) (1..n)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM NUMSEG_OFFSET_IMAGE; ADD1] THEN
      CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[GSYM IMAGE_o; o_DEF]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!i. i IN 1..SUC n ==> (z:num->B) i IN ring_carrier s`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_POW THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\i. (z:num->B)(i + 1)`) THEN ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN REWRITE_TAC[IN_NUMSEG] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:num`; `g:((num->num)->A)->B`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`d:num`; `g:((num->num)->A)->B`] THEN
  ASM_SIMP_TAC[ARITH_RULE `d <= n ==> d <= SUC n`] THEN
  ABBREV_TAC
   `u = IMAGE (\i. (z:num->B)(i + 1)) (1..n) UNION
        IMAGE (h:A->B) (ring_carrier k)` THEN
  SUBGOAL_THEN
   `(!j. j IN 1..n ==> (z:num->B)(j + 1) IN u) /\
    (!c. c IN ring_carrier k ==> (h:A->B) c IN u)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(1:num) IN 1..SUC n` ASSUME_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated s
     (IMAGE (x:num->B) (1..SUC n) UNION IMAGE (h:A->B) (ring_carrier k)) =
    subring_generated s (x 1 INSERT u)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRINGS_GENERATED_EQ THEN
    REWRITE_TAC[SUBSET; FORALL_IN_INSERT; FORALL_IN_UNION;
                FORALL_IN_IMAGE] THEN
    SUBGOAL_THEN
     `(x:num->B) 1 IN ring_carrier(subring_generated s (x 1 INSERT u))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_SIMP_TAC[IN_INSERT];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i = 1` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `i - 1 IN 1..n /\ i - 1 + 1 IN 1..SUC n`
      STRIP_ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN
        REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(x:num->B) i =
        ring_add s (z((i - 1) + 1)) (ring_pow s (x 1) (e EXP (i - 1)))`
      SUBST1_TAC THENL
       [SUBGOAL_THEN `i - 1 + 1 = i` SUBST1_TAC THENL
         [RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN ASM_ARITH_TAC;
          ALL_TAC] THEN
        EXPAND_TAC "z" THEN
        ASM_SIMP_TAC[RING_POW; RING_RULE
         `ring_add r (ring_sub r a b) b = (a:A)`];
        ALL_TAC] THEN
      MATCH_MP_TAC RING_ADD_IN_SUBRING_GENERATED THEN
      ASM_SIMP_TAC[RING_POW_IN_SUBRING_GENERATED] THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_INSERT];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_SIMP_TAC[IN_INSERT];
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
      ALL_TAC] THEN
    UNDISCH_TAC
     `IMAGE (\i. (z:num->B)(i + 1)) (1..n) UNION
      IMAGE (h:A->B) (ring_carrier k) = u` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      EXPAND_TAC "z" THEN
      FIRST_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `i + 1 IN 1..SUC n` ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN
        REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!j. j IN 1..SUC n
            ==> (x:num->B) j IN
                ring_carrier(subring_generated s
                  (IMAGE x (1..SUC n) UNION IMAGE (h:A->B) (ring_carrier k)))`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
        ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
        ASM_SIMP_TAC[RING_POW_IN_SUBRING_GENERATED]];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_algebra
     (subring_generated s u,
      subring_generated s
       (IMAGE (x:num->B) (1..SUC n) UNION IMAGE (h:A->B) (ring_carrier k)))
     I`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_ALGEBRA_ADJOIN_INTEGRAL THEN
    ASM_SIMP_TAC[FINITE_ALGEBRA_EPIMORPHISM; RING_EPIMORPHISM_I];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring k (1..d):((num->num)->A)ring`; `subring_generated s u:B ring`;
    `subring_generated s
      (IMAGE (x:num->B) (1..SUC n) UNION IMAGE (h:A->B) (ring_carrier k))`;
    `g:((num->num)->A)->B`; `I:B->B`] FINITE_ALGEBRA_TRANS) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT; CONJUNCT2 SUBRING_GENERATED] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[finite_algebra]; ALL_TAC] THEN
  UNDISCH_TAC
   `ring_monomorphism (poly_ring k (1..d),subring_generated s u)
                      (g:((num->num)->A)->B)` THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT; CONJUNCT2 SUBRING_GENERATED] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Noether normalization in the usual form, for a finite-type algebra over a *)
(* field.                                                                    *)
(* ------------------------------------------------------------------------- *)

let NOETHER_NORMALIZATION = prove
 (`!(k:A ring) (s:B ring) h.
        field k /\ finite_type_algebra (k,s) h /\ ~trivial_ring s
        ==> ?d g. ring_monomorphism(poly_ring k (1..d),s) g /\
                  (!c. c IN ring_carrier k ==> g(poly_const k c) = h c) /\
                  finite_algebra (poly_ring k (1..d),s) g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_type_algebra] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FINITE_INDEX_NUMSEG]) THEN
  ABBREV_TAC `n = CARD(b:B->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->B` (SUBST_ALL_TAC o CONJUNCT2)) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `n:num`; `x:num->B`]
    NOETHER_NORMALIZATION_SUBRING) THEN
  ONCE_REWRITE_TAC[UNION_COMM] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Zariski's lemma: a field that is a finite-type k-algebra is finite over   *)
(* k. By Noether normalization it is finite over some k[y_1,...,y_d], which  *)
(* is then a field by INTEGRAL_EXTENSION_FIELD of ANT/integral.ml, so d = 0. *)
(* In the terms of Library/fieldtheory.ml: a field extension that is of      *)
(* finite type as an algebra is a finite extension.                          *)
(* ------------------------------------------------------------------------- *)

let ZARISKI_LEMMA = prove
 (`!(k:A ring) (l:B ring) h.
        field k /\ field l /\ finite_type_algebra (k,l) h
        ==> finite_algebra (k,l) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NOETHER_NORMALIZATION) THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:num`; `g:((num->num)->A)->B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring k (1..d):((num->num)->A)ring`; `l:B ring`;
                 `g:((num->num)->A)->B`] INTEGRAL_EXTENSION_FIELD) THEN
  ASM_SIMP_TAC[FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION;
               FIELD_IMP_INTEGRAL_DOMAIN; FIELD_POLY_RING] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MATCH_MP_TAC FINITE_ALGEBRA_EPIMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC
   [`l:B ring`; `(g:((num->num)->A)->B) o poly_const k`; `I:B->B`] THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_I; algebra_homomorphism; RING_HOMOMORPHISM_I;
               o_THM; I_THM] THEN
  MATCH_MP_TAC(TAUT `(p ==> q) /\ p ==> p /\ q`) THEN
  CONJ_TAC THENL [SIMP_TAC[finite_algebra]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_ALGEBRA_TRANS THEN
  EXISTS_TAC `poly_ring k {}:((num->num)->A)ring` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_ALGEBRA_EPIMORPHISM THEN
  MATCH_MP_TAC RING_ISOMORPHISM_IMP_EPIMORPHISM THEN
  REWRITE_TAC[RING_ISOMORPHISM_POLY_RING_TRIVIAL]);;

let ZARISKI_LEMMA_FINITE_EXTENSION = prove
 (`!(k:A ring) (l:B ring) h.
        field k /\ field l /\ finite_type_algebra (k,l) h
        ==> finite_extension (k,l) h`,
  SIMP_TAC[FINITE_EXTENSION_EQ_FINITE_ALGEBRA; ZARISKI_LEMMA]);;

(* ------------------------------------------------------------------------- *)
(* Maximal ideals of finite-type algebras over a field k: their residue      *)
(* fields are finite over k, and they contract to maximal ideals along       *)
(* k-algebra maps into finite-type k-algebras.                               *)
(* ------------------------------------------------------------------------- *)

let ZARISKI_LEMMA_MAXIMAL_IDEAL = prove
 (`!(k:A ring) (s:B ring) h m.
        field k /\ finite_type_algebra (k,s) h /\ maximal_ideal s m
        ==> finite_algebra (k,quotient_ring s m) (ring_coset s m o h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ZARISKI_LEMMA THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL;
               FINITE_TYPE_ALGEBRA_QUOTIENT_RING]);;

let MAXIMAL_IDEAL_CONTRACTION_FINITE_TYPE = prove
 (`!(k:A ring) (r:B ring) (s:C ring) h h' f m.
        field k /\ finite_type_algebra (k,s) h' /\
        algebra_homomorphism (k,r,s) (h,h') f /\ maximal_ideal s m
        ==> maximal_ideal r {x | x IN ring_carrier r /\ f x IN m}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [algebra_homomorphism]) THEN
  ABBREV_TAC `p = {x | x IN ring_carrier r /\ (f:B->C) x IN m}` THEN
  SUBGOAL_THEN `prime_ideal r (p:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `s:C ring` THEN ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal r (p:B->bool) /\ ring_ideal s (m:C->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:B ring`; `s:C ring`; `f:B->C`; `p:B->bool`; `m:C->bool`]
    QUOTIENT_RING_HOMOMORPHISM_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "p" THEN SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(B->bool)->(C->bool)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_monomorphism(quotient_ring r p,quotient_ring s m)
                     (g:(B->bool)->(C->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_ALT; QUOTIENT_RING_CARRIER;
                 QUOTIENT_RING_0] THEN
    REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:B->C) a IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_COSET_EQ_IDEAL] THEN
    EXPAND_TAC "p" THEN SIMP_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM FIELD_QUOTIENT_RING] THEN
  MP_TAC(ISPECL [`k:A ring`; `quotient_ring r p:(B->bool)ring`;
                 `ring_coset r p o (h:A->B)`] INTEGRAL_EXTENSION_FIELD) THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,quotient_ring r p) (ring_coset r p o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `r:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(quotient_ring r (p:B->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_QUOTIENT_RING]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
               INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[integral_extension] THEN
  X_GEN_TAC `y:B->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:C->bool`,`:C`]
    INTEGRAL_ELEMENT_MONOMORPHIC_PREIMAGE) THEN
  EXISTS_TAC `quotient_ring s m:(C->bool)ring` THEN
  EXISTS_TAC `g:(B->bool)->(C->bool)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `finite_algebra (k,quotient_ring s m)
     ((g:(B->bool)->(C->bool)) o ring_coset r p o (h:A->B))`
  MP_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:C->bool`,`:B`; `:C->bool`,`:C`]
      FINITE_ALGEBRA_EPIMORPHIC_IMAGE) THEN
    MAP_EVERY EXISTS_TAC
     [`quotient_ring s m:(C->bool)ring`; `ring_coset s m o (h':A->C)`;
      `I:(C->bool)->(C->bool)`] THEN
    ASM_SIMP_TAC[ZARISKI_LEMMA_MAXIMAL_IDEAL; RING_EPIMORPHISM_I;
                 algebra_homomorphism; RING_HOMOMORPHISM_I; o_THM; I_THM] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:C ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
    ASM_MESON_TAC[ALGEBRA_HOMOMORPHISM_IMP_TARGET_STRUCTURE];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION) THEN
  REWRITE_TAC[integral_extension] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* A finite-type algebra s over a field is a Jacobson ring: the Jacobson     *)
(* radical is the nilradical, and an element lies in the radical of an ideal *)
(* iff it lies in every maximal ideal that contains the ideal; so the        *)
(* radical of a proper ideal is the intersection of these maximal ideals.    *)
(* For x not nilpotent, the localization of s at the powers of x is again of *)
(* finite type, and a maximal ideal of it contracts to a maximal ideal of s  *)
(* that does not contain x.                                                  *)
(* ------------------------------------------------------------------------- *)

let JACOBSON_RADICAL_EQ_NILRADICAL_FINITE_TYPE = prove
 (`!(k:A ring) (s:B ring) h.
        field k /\ finite_type_algebra (k,s) h
        ==> jacobson_radical s = radical s {ring_0 s}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[NILRADICAL_SUBSET_JACOBSON_RADICAL] THEN
  REWRITE_TAC[SUBSET; jacobson_radical; RADICAL_0; IN_ELIM_THM;
              ring_nilpotent] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o
    REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(~p /\ q) <=> q ==> p`]) THEN
  SUBGOAL_THEN
   `ring_multsys s {ring_pow s (x:B) n | n IN (:num)} /\
    (x:B) IN {ring_pow s x n | n IN (:num)} /\
    finite_type_algebra
     (s,ring_localization s {ring_pow s x n | n IN (:num)})
     (ring_fractionate s {ring_pow s x n | n IN (:num)})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MULTSYS_POWERS;
                 FINITE_TYPE_ALGEBRA_LOCALIZATION_POWERS] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
    ASM_MESON_TAC[RING_POW_1];
    ALL_TAC] THEN
  ABBREV_TAC `S = {ring_pow s (x:B) n | n IN (:num)}` THEN
  SUBGOAL_THEN `~trivial_ring(ring_localization s (S:B->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TRIVIAL_RING_LOCALIZATION] THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIV; NOT_EXISTS_THM] THEN
    X_GEN_TAC `n:num` THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN `n = 0` SUBST_ALL_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN
    ASM_SIMP_TAC[RING_POW_1; ARITH_EQ] THEN
    UNDISCH_TAC `ring_pow s (x:B) 0 = ring_0 s` THEN
    REWRITE_TAC[ring_pow] THEN DISCH_TAC THEN
    ASM_MESON_TAC[RING_MUL_LID; RING_MUL_LZERO];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MAXIMAL_IDEAL_EXISTS]) THEN
  DISCH_THEN(X_CHOOSE_TAC `m:((B#B)->bool)->bool`) THEN
  SUBGOAL_THEN
   `maximal_ideal s
     {y | y IN ring_carrier s /\ ring_fractionate s S (y:B) IN m}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `s:B ring`; `ring_localization s (S:B->bool)`; `h:A->B`;
      `ring_fractionate s (S:B->bool) o (h:A->B)`;
      `ring_fractionate s (S:B->bool)`; `m:((B#B)->bool)->bool`]
     MAXIMAL_IDEAL_CONTRACTION_FINITE_TYPE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[algebra_homomorphism; RING_HOMOMORPHISM_FRACTIONATE;
                 o_THM] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[finite_type_algebra]] THEN
    MATCH_MP_TAC FINITE_TYPE_ALGEBRA_TRANS THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_fractionate s S (x:B) IN m` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     `{y | y IN ring_carrier s /\ ring_fractionate s S (y:B) IN m}`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_NOT_IN_PRIME_IDEAL THEN
    EXISTS_TAC `ring_localization s (S:B->bool)` THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; RING_UNIT_FRACTIONATE]]);;

let IN_RADICAL_MAXIMAL_IDEALS_FINITE_TYPE = prove
 (`!(k:A ring) (s:B ring) h j x.
        field k /\ finite_type_algebra (k,s) h /\ ring_ideal s j
        ==> (x IN radical s j <=>
             x IN ring_carrier s /\
             !m. maximal_ideal s m /\ j SUBSET m ==> x IN m)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_SIMP_TAC[IN_RADICAL_PRIME_IDEALS] THEN
    MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL];
    STRIP_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,s) (h:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[finite_type_algebra]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `quotient_ring s j:(B->bool)ring`;
                 `ring_coset s j o (h:A->B)`]
    JACOBSON_RADICAL_EQ_NILRADICAL_FINITE_TYPE) THEN
  ASM_SIMP_TAC[FINITE_TYPE_ALGEBRA_QUOTIENT_RING] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_coset s j (x:B)` o
    REWRITE_RULE[EXTENSION]) THEN
  REWRITE_TAC[jacobson_radical; RADICAL_0; IN_ELIM_THM; ring_nilpotent] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `M:(B->bool)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `{a | a IN ring_carrier s /\ ring_coset s j (a:B) IN M}`) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `s:B ring`; `quotient_ring s j:(B->bool)ring`; `h:A->B`;
        `ring_coset s j o (h:A->B)`; `ring_coset s (j:B->bool)`;
        `M:(B->bool)->bool`] MAXIMAL_IDEAL_CONTRACTION_FINITE_TYPE) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FINITE_TYPE_ALGEBRA_QUOTIENT_RING; algebra_homomorphism;
                   RING_HOMOMORPHISM_RING_COSET; o_THM];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `a:B` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(a:B) IN ring_carrier s` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_coset s j (a:B) = j` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_COSET_EQ_IDEAL]; ALL_TAC] THEN
      ASM_MESON_TAC[QUOTIENT_RING_0; IN_RING_IDEAL_0;
                    MAXIMAL_IMP_RING_IDEAL]];
    ASM_REWRITE_TAC[radical; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`s:B ring`; `j:B->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)]) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_POW]]);;

let RADICAL_EQ_INTERS_MAXIMAL_IDEALS_FINITE_TYPE = prove
 (`!(k:A ring) (s:B ring) h j.
        field k /\ finite_type_algebra (k,s) h /\ proper_ideal s j
        ==> radical s j = INTERS {m | maximal_ideal s m /\ j SUBSET m}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `x:B` THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `j:B->bool`; `x:B`]
    IN_RADICAL_MAXIMAL_IDEALS_FINITE_TYPE) THEN
  ASM_SIMP_TAC[PROPER_IMP_RING_IDEAL] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_INTERS; IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> (p /\ q <=> q)`) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_SUPERIDEAL_EXISTS) THEN
  MESON_TAC[MAXIMAL_IDEAL_IMP_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Varieties V(J) in k^s and vanishing ideals I(P) in k[s]. The points of    *)
(* k^s are the members of cartesian_product s (\v. ring_carrier k), so a     *)
(* point is determined by its coordinates; a function a with a v in k for    *)
(* all v in s gives the point RESTRICTION s a. Only the members of j in the  *)
(* carrier of poly_ring k s restrict the variety, and only the members of    *)
(* pts that are points of k^s restrict the vanishing ideal. Both maps are    *)
(* antitone, a set P of points lies in V(I(P)) and a set J of polynomials in *)
(* I(V(J)), I(P) is an ideal, and V(J) is the variety of the ideal that J    *)
(* generates.                                                                *)
(* ------------------------------------------------------------------------- *)

let ring_variety = new_definition
 `ring_variety (k:A ring) (s:V->bool) (j:((V->num)->A)->bool) =
        {x | x IN cartesian_product s (\v. ring_carrier k) /\
             !p. p IN ring_carrier(poly_ring k s) /\ p IN j
                 ==> poly_evaluate k p x = ring_0 k}`;;

let ring_vanishing_ideal = new_definition
 `ring_vanishing_ideal (k:A ring) (s:V->bool) (pts:((V->A)->bool)) =
        {p | p IN ring_carrier(poly_ring k s) /\
             !x. x IN cartesian_product s (\v. ring_carrier k) /\ x IN pts
                 ==> poly_evaluate k p x = ring_0 k}`;;

let RING_VARIETY_SUBSET = prove
 (`!(k:A ring) (s:V->bool) j.
        ring_variety k s j SUBSET cartesian_product s (\v. ring_carrier k)`,
  REWRITE_TAC[ring_variety; SUBSET_RESTRICT]);;

let RING_VANISHING_IDEAL_SUBSET = prove
 (`!(k:A ring) (s:V->bool) pts.
        ring_vanishing_ideal k s pts SUBSET ring_carrier(poly_ring k s)`,
  REWRITE_TAC[ring_vanishing_ideal; SUBSET_RESTRICT]);;

let RING_VARIETY_RESTRICT = prove
 (`!(k:A ring) (s:V->bool) j.
        ring_variety k s j =
        ring_variety k s (ring_carrier(poly_ring k s) INTER j)`,
  REWRITE_TAC[ring_variety; IN_INTER; CONJ_ASSOC]);;

let RING_VANISHING_IDEAL_RESTRICT = prove
 (`!(k:A ring) (s:V->bool) pts.
        ring_vanishing_ideal k s pts =
        ring_vanishing_ideal k s
         (cartesian_product s (\v. ring_carrier k) INTER pts)`,
  REWRITE_TAC[ring_vanishing_ideal; IN_INTER; CONJ_ASSOC]);;

let RING_VARIETY_ANTIMONO = prove
 (`!(k:A ring) (s:V->bool) j j'.
        j SUBSET j' ==> ring_variety k s j' SUBSET ring_variety k s j`,
  REWRITE_TAC[SUBSET; ring_variety; IN_ELIM_THM] THEN MESON_TAC[]);;

let RING_VANISHING_IDEAL_ANTIMONO = prove
 (`!(k:A ring) (s:V->bool) pts pts'.
        pts SUBSET pts'
        ==> ring_vanishing_ideal k s pts' SUBSET ring_vanishing_ideal k s pts`,
  REWRITE_TAC[SUBSET; ring_vanishing_ideal; IN_ELIM_THM] THEN MESON_TAC[]);;

let SUBSET_RING_VARIETY_RING_VANISHING_IDEAL = prove
 (`!(k:A ring) (s:V->bool) pts.
        pts SUBSET cartesian_product s (\v. ring_carrier k)
        ==> pts SUBSET ring_variety k s (ring_vanishing_ideal k s pts)`,
  REWRITE_TAC[SUBSET; ring_variety; ring_vanishing_ideal; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let SUBSET_RING_VANISHING_IDEAL_RING_VARIETY = prove
 (`!(k:A ring) (s:V->bool) j.
        j SUBSET ring_carrier(poly_ring k s)
        ==> j SUBSET ring_vanishing_ideal k s (ring_variety k s j)`,
  REWRITE_TAC[SUBSET; ring_variety; ring_vanishing_ideal; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let RING_IDEAL_RING_VANISHING_IDEAL = prove
 (`!(k:A ring) (s:V->bool) pts.
        ring_ideal (poly_ring k s) (ring_vanishing_ideal k s pts)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!x. x IN cartesian_product s (\v. ring_carrier k)
        ==> ring_ideal (poly_ring k s)
             (ring_kernel (poly_ring k s,k)
                          (\p. poly_evaluate k p (x:V->A)))`
  MP_TAC THENL
   [REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EVALUATE THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    REWRITE_TAC[ring_ideal; ring_kernel; ring_vanishing_ideal; SUBSET;
                IN_ELIM_THM] THEN
    MESON_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL]]);;

let RING_VARIETY_IDEAL_GENERATED = prove
 (`!(k:A ring) (s:V->bool) j.
        ring_variety k s (ideal_generated (poly_ring k s) j) =
        ring_variety k s j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_variety; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:V->A` THEN
  ASM_CASES_TAC `(x:V->A) IN cartesian_product s (\v. ring_carrier k)` THEN
  ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL [MESON_TAC[IDEAL_GENERATED_INC_GEN]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (k:A ring) (s:V->bool)`;
    `ring_vanishing_ideal k s {x:V->A}`;
    `j:((V->num)->A)->bool`] IDEAL_GENERATED_MINIMAL_EQ) THEN
  REWRITE_TAC[RING_IDEAL_RING_VANISHING_IDEAL] THEN
  REWRITE_TAC[ring_vanishing_ideal; SUBSET; IN_INTER; IN_ELIM_THM;
              IN_SING] THEN
  ASM_MESON_TAC[]);;

let RESTRICTION_IN_RING_VARIETY = prove
 (`!(k:A ring) (s:V->bool) j x.
        RESTRICTION s x IN ring_variety k s j <=>
        (!v. v IN s ==> x v IN ring_carrier k) /\
        (!p. p IN ring_carrier(poly_ring k s) /\ p IN j
             ==> poly_evaluate k p x = ring_0 k)`,
  SIMP_TAC[ring_variety; IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT;
           POLY_EVALUATE_RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* The weak Nullstellensatz, for k algebraically closed and s finite: every  *)
(* maximal ideal m of k[s] is the ideal of a point. By Zariski's lemma       *)
(* k[s]/m is finite, so algebraic, over k, hence equal to k. The point is    *)
(* given first by its coordinates (WEAK_NULLSTELLENSATZ) and then as a point *)
(* of k^s (WEAK_NULLSTELLENSATZ_POINT). So the maximal ideals of k[s] are    *)
(* the ideals generated by the X_v - a v for the points a, the variety of a  *)
(* proper ideal is not empty, and a set of polynomials without a common zero *)
(* generates the unit ideal.                                                 *)
(* ------------------------------------------------------------------------- *)

let WEAK_NULLSTELLENSATZ = prove
 (`!(k:A ring) (s:V->bool) j.
        algebraically_closed_field k /\ FINITE s /\
        maximal_ideal (poly_ring k s) j
        ==> ?a. (!v. v IN s ==> a v IN ring_carrier k) /\
                !p. p IN ring_carrier (poly_ring k s)
                    ==> (p IN j <=> poly_evaluate k p a = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring k s,quotient_ring (poly_ring k s) j)
      (ring_coset (poly_ring k s) (j:((V->num)->A)->bool)) /\
    field(quotient_ring (poly_ring k s) j)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; FIELD_QUOTIENT_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k,quotient_ring (poly_ring k s) j)
      ((ring_coset (poly_ring k s) j o poly_const k):A->((V->num)->A)->bool)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (k:A ring) (s:V->bool)` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism (k,quotient_ring (poly_ring k s) j)
      ((ring_coset (poly_ring k s) j o poly_const k):A->((V->num)->A)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_NO_PROPER_ALGEBRAIC_EXTENSION THEN
    ASM_REWRITE_TAC[algebraic_extension] THEN
    X_GEN_TAC `y:((V->num)->A)->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC] THEN
    MP_TAC(ISPECL [`k:A ring`; `poly_ring (k:A ring) (s:V->bool)`;
                   `poly_const k:A->(V->num)->A`;
                   `j:((V->num)->A)->bool`] ZARISKI_LEMMA_MAXIMAL_IDEAL) THEN
    ASM_SIMP_TAC[FINITE_TYPE_ALGEBRA_POLY_RING] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION) THEN
    REWRITE_TAC[integral_extension] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN s
        ==> ?c. c IN ring_carrier k /\
                ring_coset (poly_ring k s) j (poly_const k c) =
                ring_coset (poly_ring k s) (j:((V->num)->A)->bool)
                           (poly_var k (v:V))`
  MP_TAC THENL
   [X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[ring_epimorphism] o
      MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_coset (poly_ring k s) (j:((V->num)->A)->bool) (poly_var k v)`) THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (k:A ring) (s:V->bool)` THEN
    ASM_REWRITE_TAC[POLY_VAR];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `a:V->A` THEN DISCH_TAC THEN EXISTS_TAC `a:V->A` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring k s,k) (\p. poly_evaluate k p (a:V->A))`
  ASSUME_TAC THENL
   [REWRITE_TAC[poly_evaluate; ETA_AX] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring k s)
        ==> ring_coset (poly_ring k s) j p =
            ring_coset (poly_ring k s) (j:((V->num)->A)->bool)
             (poly_const k (poly_evaluate k p (a:V->A)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(V->num)->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `quotient_ring (poly_ring k s) (j:((V->num)->A)->bool)`;
      `s:V->bool`;
      `(ring_coset (poly_ring k s) j o poly_const k):A->((V->num)->A)->bool`;
      `\v:V. ring_coset (poly_ring k s) (j:((V->num)->A)->bool)
                        (poly_var k v)`]
     POLY_EXTEND_UNIQUE) THEN
    DISCH_THEN(fun th ->
      MP_TAC(ISPECL [`ring_coset (poly_ring k s) (j:((V->num)->A)->bool)`;
                     `p:(V->num)->A`] th) THEN
      MP_TAC(ISPECL
       [`(ring_coset (poly_ring k (s:V->bool)) (j:((V->num)->A)->bool) o
          poly_const k) o (\p. poly_evaluate k p (a:V->A))`;
        `p:(V->num)->A`] th)) THEN
    ASM_SIMP_TAC[o_THM; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                 POLY_EVALUATE_CONST; POLY_EVALUATE_VAR] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `p:(V->num)->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `poly_evaluate k p (a:V->A) IN ring_carrier k` ASSUME_TAC THENL
   [REWRITE_TAC[POLY_EVALUATE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (s:V->bool)`; `j:((V->num)->A)->bool`;
                 `p:(V->num)->A`] RING_COSET_EQ_IDEAL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `quotient_ring (poly_ring k (s:V->bool))
                                (j:((V->num)->A)->bool)`;
                 `(ring_coset (poly_ring k s) j o poly_const k):
                  A->((V->num)->A)->bool`] RING_MONOMORPHISM_ALT_EQ) THEN
  ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM; o_THM; QUOTIENT_RING_0]);;

let WEAK_NULLSTELLENSATZ_POINT = prove
 (`!(k:A ring) (s:V->bool) j.
        algebraically_closed_field k /\ FINITE s /\
        maximal_ideal (poly_ring k s) j
        ==> ?x. x IN cartesian_product s (\v. ring_carrier k) /\
                !p. p IN ring_carrier (poly_ring k s)
                    ==> (p IN j <=> poly_evaluate k p x = ring_0 k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `a:V->A` STRIP_ASSUME_TAC o
    MATCH_MP WEAK_NULLSTELLENSATZ) THEN
  EXISTS_TAC `RESTRICTION s (a:V->A)` THEN
  ASM_SIMP_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; POLY_EVALUATE_RESTRICTION]);;

let MAXIMAL_IDEAL_POLY_RING_ALGEBRAICALLY_CLOSED = prove
 (`!(k:A ring) (s:V->bool) j.
        algebraically_closed_field k /\ FINITE s
        ==> (maximal_ideal (poly_ring k s) j <=>
             ?a. (!v. v IN s ==> a v IN ring_carrier k) /\
                 j = ideal_generated (poly_ring k s)
                      {poly_sub k (poly_var k v) (poly_const k (a v)) |
                       v IN s})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:V->bool`; `j:((V->num)->A)->bool`]
      WEAK_NULLSTELLENSATZ) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `a:V->A` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_POLY_POINT] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[MAXIMAL_IDEAL_IMP_SUBSET; SUBSET];
    DISCH_THEN(X_CHOOSE_THEN `a:V->A` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_POLY_POINT; MAXIMAL_IDEAL_POLY_POINT]]);;

let RING_VARIETY_EQ_EMPTY = prove
 (`!(k:A ring) (s:V->bool) j.
        algebraically_closed_field k /\ FINITE s /\
        ring_ideal (poly_ring k s) j
        ==> (ring_variety k s j = {} <=> j = ring_carrier(poly_ring k s))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (s:V->bool)`;
                   `j:((V->num)->A)->bool`] MAXIMAL_SUPERIDEAL_EXISTS) THEN
    ASM_REWRITE_TAC[PROPER_IDEAL_ALT] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:((V->num)->A)->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `s:V->bool`; `m:((V->num)->A)->bool`]
      WEAK_NULLSTELLENSATZ_POINT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:V->A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `ring_variety k s (j:((V->num)->A)->bool) = {}` THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; ring_variety; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `a:V->A`) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ring_variety; EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
  X_GEN_TAC `x:V->A` THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1(poly_ring (k:A ring) (s:V->bool))` o
    CONJUNCT2) THEN
  REWRITE_TAC[RING_1] THEN REWRITE_TAC[POLY_RING; POLY_EVALUATE_1] THEN
  ASM_MESON_TAC[FIELD_NONTRIVIAL; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]);;

let WEAK_NULLSTELLENSATZ_GENERATORS = prove
 (`!(k:A ring) (s:V->bool) j.
        algebraically_closed_field k /\ FINITE s
        ==> (ring_variety k s j = {} <=>
             ideal_generated (poly_ring k s) j = ring_carrier(poly_ring k s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:V->bool`;
                 `ideal_generated (poly_ring (k:A ring) (s:V->bool)) j`]
    RING_VARIETY_EQ_EMPTY) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; RING_VARIETY_IDEAL_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The strong Nullstellensatz I(V(J)) = radical J. It follows from the weak  *)
(* form, since radical J is the intersection of the maximal ideals           *)
(* containing J. For a set J that is not an ideal, I(V(J)) is the radical of *)
(* the ideal that J generates.                                               *)
(* ------------------------------------------------------------------------- *)

let STRONG_NULLSTELLENSATZ = prove
 (`!(k:A ring) (s:V->bool) j.
        algebraically_closed_field k /\ FINITE s /\
        ring_ideal (poly_ring k s) j
        ==> ring_vanishing_ideal k s (ring_variety k s j) =
            radical (poly_ring k s) j`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `p:(V->num)->A` THEN
  MP_TAC(ISPECL [`k:A ring`; `poly_ring (k:A ring) (s:V->bool)`;
                 `poly_const k:A->(V->num)->A`; `j:((V->num)->A)->bool`;
                 `p:(V->num)->A`] IN_RADICAL_MAXIMAL_IDEALS_FINITE_TYPE) THEN
  ASM_SIMP_TAC[FINITE_TYPE_ALGEBRA_POLY_RING] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ring_vanishing_ideal; ring_variety; IN_ELIM_THM] THEN
  ASM_CASES_TAC `(p:(V->num)->A) IN ring_carrier(poly_ring k s)` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `m:((V->num)->A)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:V->bool`; `m:((V->num)->A)->bool`]
      WEAK_NULLSTELLENSATZ_POINT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:V->A` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SUBSET];
    X_GEN_TAC `x:V->A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `{q | q IN ring_carrier(poly_ring k s) /\
           poly_evaluate k q (x:V->A) = ring_0 k}`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
    ASM_SIMP_TAC[MAXIMAL_IDEAL_POLY_POINT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[SUBSET; RING_IDEAL_IMP_SUBSET]]);;

let STRONG_NULLSTELLENSATZ_GENERATORS = prove
 (`!(k:A ring) (s:V->bool) j.
        algebraically_closed_field k /\ FINITE s
        ==> ring_vanishing_ideal k s (ring_variety k s j) =
            radical (poly_ring k s) (ideal_generated (poly_ring k s) j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:V->bool`;
                 `ideal_generated (poly_ring (k:A ring) (s:V->bool)) j`]
    STRONG_NULLSTELLENSATZ) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; RING_VARIETY_IDEAL_GENERATED]);;
