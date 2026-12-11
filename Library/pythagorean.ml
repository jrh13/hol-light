(* ========================================================================= *)
(* Pythagorean triples, and Fermat's theorem that the sum of two nonzero     *)
(* fourth powers is not a square.                                            *)
(*                                                                           *)
(*   PYTHAGOREAN_TRIPLE_PRIMITIVE                                            *)
(*     for coprime a and b with a odd, a^2 + b^2 = c^2 implies               *)
(*       a = m^2 - n^2 (stated as a + n^2 = m^2), b = 2 m n, c = m^2 + n^2   *)
(*     for coprime m and n of different parity.                              *)
(*   PYTHAGOREAN_TRIPLE                                                      *)
(*     a^2 + b^2 = c^2 if and only if, up to the order of a and b,           *)
(*       a = k (m^2 - n^2), b = k (2 m n), c = k (m^2 + n^2), n <= m         *)
(*     (Euclid's formula; all natural numbers, zero included).               *)
(*   FERMAT_QUARTIC, FERMAT_QUARTIC_INT                                      *)
(*     x^4 + y^4 = z^2 implies x = 0 or y = 0, for natural numbers and for   *)
(*     integers.                                                             *)
(*   FLT4, FLT4_INT                                                          *)
(*     x^4 + y^4 = z^4 implies x = 0 or y = 0: Fermat's Last Theorem for the *)
(*     exponent 4, for natural numbers and for integers.                     *)
(*                                                                           *)
(* The proofs are the classical ones. For a primitive triple with a odd, b   *)
(* is even (two odd squares add up to 2 modulo 4:                            *)
(* SUM_ODD_SQUARES_NOT_SQUARE), so b = 2 w and c = a + 2 u, and then         *)
(* u (a + u) = w^2 with coprime factors, which are therefore squares         *)
(* (COPRIME_POW). The general formula follows on division by gcd(a,b).       *)
(* Fermat's descent (FERMAT_QUARTIC_DESCENT_STEP): if x^4 + y^4 = z^2 with   *)
(* coprime x and y, x odd, then x^2 = m^2 - n^2, y^2 = 2 m n, z = m^2 + n^2, *)
(* and again x = r^2 - s^2, n = 2 r s, m = r^2 + s^2; so                     *)
(* (y / 2)^2 = r s (r^2 + s^2) with pairwise coprime factors, whence         *)
(* r = a^2, s = b^2, r^2 + s^2 = c^2 and a^4 + b^4 = c^2 with c <= m < z.    *)
(* ========================================================================= *)

needs "Library/prime.ml";;

(* ------------------------------------------------------------------------- *)
(* Two parity lemmas.                                                        *)
(* ------------------------------------------------------------------------- *)

(* The sum of two odd squares is 2 modulo 4, so it is not a square.          *)
let SUM_ODD_SQUARES_NOT_SQUARE = prove
 (`!a b c:num. ODD a /\ ODD b ==> ~(a EXP 2 + b EXP 2 = c EXP 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ODD_EXISTS; ADD1] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `i:num` SUBST1_TAC) (X_CHOOSE_THEN `j:num` SUBST1_TAC)) THEN
  DISJ_CASES_THEN MP_TAC (SPEC `c:num` EVEN_OR_ODD) THENL
   [REWRITE_TAC[EVEN_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (NUM_RING
     `(2 * i + 1) EXP 2 + (2 * j + 1) EXP 2 = (2 * k) EXP 2
      ==> 2 * (i EXP 2 + i + j EXP 2 + j) + 1 = 2 * k EXP 2`)) THEN
    DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
    REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH];
    DISCH_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
    REWRITE_TAC[EVEN_ADD; EVEN_EXP; EVEN_MULT; ARITH] THEN
    ASM_REWRITE_TAC[GSYM NOT_ODD]]);;

(* ------------------------------------------------------------------------- *)
(* Primitive Pythagorean triples: for coprime a, b with a odd,               *)
(* a^2 + b^2 = c^2 gives a = m^2 - n^2, b = 2 m n, c = m^2 + n^2. The first  *)
(* equation is stated without subtraction, as a + n^2 = m^2.                 *)
(* ------------------------------------------------------------------------- *)

let PYTHAGOREAN_TRIPLE_PRIMITIVE = prove
 (`!a b c:num.
        coprime(a,b) /\ ODD a /\ a EXP 2 + b EXP 2 = c EXP 2
        ==> ?m n. coprime(m,n) /\ (ODD m <=> EVEN n) /\
                  a + n EXP 2 = m EXP 2 /\ b = 2 * m * n /\
                  c = m EXP 2 + n EXP 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `EVEN b` MP_TAC THENL
   [REWRITE_TAC[GSYM NOT_ODD] THEN
    ASM_MESON_TAC[SUM_ODD_SQUARES_NOT_SQUARE];
    GEN_REWRITE_TAC LAND_CONV [EVEN_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num` SUBST_ALL_TAC)] THEN
  SUBGOAL_THEN `a:num <= c` MP_TAC THENL
   [MATCH_MP_TAC(MESON[EXP_MONO_LE; ARITH_RULE `~(2 = 0)`]
     `a EXP 2 <= c EXP 2 ==> a <= c`) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[LE_ADD];
    GEN_REWRITE_TAC LAND_CONV [LE_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC)] THEN
  SUBGOAL_THEN `~EVEN a` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOT_EVEN]; ALL_TAC] THEN
  SUBGOAL_THEN `EVEN d` MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o AP_TERM `EVEN`) THEN
    ASM_REWRITE_TAC[EVEN_ADD; EVEN_EXP; EVEN_MULT; ARITH] THEN
    CONV_TAC TAUT;
    GEN_REWRITE_TAC LAND_CONV [EVEN_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num` SUBST_ALL_TAC)] THEN
  SUBGOAL_THEN `u * (a + u) = w EXP 2` ASSUME_TAC THENL
   [UNDISCH_TAC `a EXP 2 + (2 * w) EXP 2 = (a + 2 * u) EXP 2` THEN
    CONV_TAC NUM_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(u:num,a + u)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`u * (a + u) = w EXP 2`; `coprime(a,2 * w)`] THEN
    REWRITE_TAC[EXP_2] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `u:num`; `a + u:num`; `w:num`] COPRIME_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `m:num`
   (fun th -> ASSUME_TAC(CONJUNCT2 th) THEN SUBST_ALL_TAC(CONJUNCT1 th)))) THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `n:num`] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `coprime(n EXP 2,a + n EXP 2)` THEN
    ASM_REWRITE_TAC[COPRIME_EXP2; ARITH_EQ] THEN MESON_TAC[COPRIME_SYM];
    MP_TAC(AP_TERM `ODD` (ASSUME `a + n EXP 2 = m EXP 2`)) THEN
    REWRITE_TAC[ODD_ADD; ODD_EXP; ARITH_EQ; ASSUME `ODD a`; GSYM NOT_ODD] THEN
    CONV_TAC TAUT;
    ASM_REWRITE_TAC[];
    AP_TERM_TAC THEN
    SUBGOAL_THEN `w EXP 2 = (m * n) EXP 2` MP_TAC THENL
     [UNDISCH_TAC `n EXP 2 * (a + n EXP 2) = w EXP 2` THEN
      ASM_REWRITE_TAC[MULT_EXP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[MULT_SYM];
      REWRITE_TAC[EXP_MONO_EQ; ARITH_EQ]];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ARITH_TAC]);;

(* Conversely the three numbers of the formula form a triple.                *)
let PYTHAGOREAN_TRIPLE_CONVERSE = prove
 (`!a m n:num.
        a + n EXP 2 = m EXP 2
        ==> a EXP 2 + (2 * m * n) EXP 2 = (m EXP 2 + n EXP 2) EXP 2`,
  CONV_TAC NUM_RING);;

(* ------------------------------------------------------------------------- *)
(* Euclid's formula for all Pythagorean triples of natural numbers: up to    *)
(* the order of a and b they are the multiples of the triples                *)
(* m^2 - n^2, 2 m n, m^2 + n^2 with n <= m.                                  *)
(* ------------------------------------------------------------------------- *)

let PYTHAGOREAN_TRIPLE = prove
 (`!a b c:num.
        a EXP 2 + b EXP 2 = c EXP 2 <=>
        ?k m n. n <= m /\
                (a = k * (m EXP 2 - n EXP 2) /\ b = k * 2 * m * n \/
                 a = k * 2 * m * n /\ b = k * (m EXP 2 - n EXP 2)) /\
                c = k * (m EXP 2 + n EXP 2)`,
  let lemma = prove
   (`!u v w h:num.
        coprime(u,v) /\ ODD u /\ u EXP 2 + v EXP 2 = w EXP 2
        ==> ?m n. n <= m /\ u * h = h * (m EXP 2 - n EXP 2) /\
                  v * h = h * 2 * m * n /\ h * w = h * (m EXP 2 + n EXP 2)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP PYTHAGOREAN_TRIPLE_PRIMITIVE) THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
    SUBGOAL_THEN `n <= m /\ m EXP 2 - n EXP 2 = u` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC(MESON[EXP_MONO_LE; ARITH_RULE `~(2 = 0)`]
         `n EXP 2 <= m EXP 2 ==> n <= m`);
        ALL_TAC] THEN
      UNDISCH_TAC `u + n EXP 2 = m EXP 2` THEN ARITH_TAC;
      ASM_REWRITE_TAC[MULT_AC]]) in
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN MP_TAC(SPECL [`a:num`; `b:num`] GCD_COPRIME_EXISTS) THEN
    SPEC_TAC(`gcd(a:num,b)`,`h:num`) THEN GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC
       (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
    ASM_CASES_TAC `h = 0` THENL
     [UNDISCH_THEN `h = 0` SUBST_ALL_TAC THEN
      MAP_EVERY EXISTS_TAC [`0`; `0`; `0`] THEN
      REWRITE_TAC[MULT_CLAUSES; LE_REFL] THEN
      FIRST_X_ASSUM(MP_TAC o SYM o check (is_eq o concl)) THEN
      REWRITE_TAC[MULT_CLAUSES; EXP_ZERO; ARITH_EQ; ADD_CLAUSES; EXP_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:num) divides c` MP_TAC THENL
     [MATCH_MP_TAC DIVIDES_EXP2_REV THEN EXISTS_TAC `2` THEN
      REWRITE_TAC[ARITH_EQ] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      REWRITE_TAC[divides] THEN EXISTS_TAC `u EXP 2 + v EXP 2` THEN
      CONV_TAC NUM_RING;
      GEN_REWRITE_TAC LAND_CONV [divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:num` SUBST_ALL_TAC)] THEN
    SUBGOAL_THEN `u EXP 2 + v EXP 2 = w EXP 2` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(u * h) EXP 2 + (v * h) EXP 2 = (h * w) EXP 2`; `~(h = 0)`] THEN
      CONV_TAC NUM_RING;
      ALL_TAC] THEN
    EXISTS_TAC `h:num` THEN
    FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP COPRIME_ODD_CASES) THENL
     [MP_TAC(SPECL [`u:num`; `v:num`; `w:num`; `h:num`] lemma);
      MP_TAC(SPECL [`v:num`; `u:num`; `w:num`; `h:num`] lemma) THEN
      ONCE_REWRITE_TAC[COPRIME_SYM; ADD_SYM]] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`k:num`; `m:num`; `n:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
    DISCH_THEN(DISJ_CASES_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (MESON[EXP_MONO_LE; LE_EXISTS]
     `n <= m ==> ?d. m EXP 2 = n EXP 2 + d`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` (fun th ->
      SUBST1_TAC(MATCH_MP (ARITH_RULE `x:num = y + d ==> x - y = d`) th) THEN
      MP_TAC th)) THEN
    CONV_TAC NUM_RING]);;

(* ------------------------------------------------------------------------- *)
(* Fermat's descent: a solution of x^4 + y^4 = z^2 in nonzero coprime x, y   *)
(* gives another one with a smaller z.                                       *)
(* ------------------------------------------------------------------------- *)

let FERMAT_QUARTIC_DESCENT_STEP = prove
 (`!x y z:num.
        coprime(x,y) /\ ~(x = 0) /\ ~(y = 0) /\ x EXP 4 + y EXP 4 = z EXP 2
        ==> ?a b c. ~(a = 0) /\ ~(b = 0) /\
                    a EXP 4 + b EXP 4 = c EXP 2 /\ c < z`,
  let lemma = prove
   (`!x y z:num.
        coprime(x,y) /\ ODD x /\ ~(y = 0) /\ x EXP 4 + y EXP 4 = z EXP 2
        ==> ?a b c. ~(a = 0) /\ ~(b = 0) /\
                    a EXP 4 + b EXP 4 = c EXP 2 /\ c < z`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`x EXP 2`; `y EXP 2`; `z:num`]
      PYTHAGOREAN_TRIPLE_PRIMITIVE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COPRIME_EXP2; ODD_EXP; EXP_EXP] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `n:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
       STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN `0 < n EXP 2` ASSUME_TAC THENL
     [REWRITE_TAC[LT_NZ; EXP_EQ_0; ARITH_EQ] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `y EXP 2 = 2 * m * 0` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; EXP_EQ_0; ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `EVEN y` MP_TAC THENL
     [MP_TAC(AP_TERM `EVEN` (ASSUME `y EXP 2 = 2 * m * n`)) THEN
      REWRITE_TAC[EVEN_EXP; EVEN_MULT; ARITH];
      GEN_REWRITE_TAC LAND_CONV [EVEN_EXISTS] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:num` SUBST_ALL_TAC)] THEN
    MP_TAC(SPECL [`x:num`; `n:num`; `m:num`]
      PYTHAGOREAN_TRIPLE_PRIMITIVE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`x EXP 2 + n EXP 2 = m EXP 2`; `coprime(m:num,n)`] THEN
      REWRITE_TAC[EXP_2] THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `s:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))))) THEN
    SUBGOAL_THEN `(r * s) * (r EXP 2 + s EXP 2) = w EXP 2` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(2 * w) EXP 2 = 2 * m * n`; `n = 2 * r * s`;
        `m = r EXP 2 + s EXP 2`] THEN
      CONV_TAC NUM_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `coprime(r * s,r EXP 2 + s EXP 2)` ASSUME_TAC THENL
     [UNDISCH_TAC `coprime(r:num,s)` THEN REWRITE_TAC[EXP_2] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    MP_TAC(SPECL [`2`; `r * s:num`; `r EXP 2 + s EXP 2`; `w:num`]
      COPRIME_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num` (X_CHOOSE_THEN `c:num`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`2`; `r:num`; `s:num`; `t:num`] COPRIME_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`a:num`; `b:num`; `c:num`] THEN
    REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`0 < n EXP 2`; `n = 2 * r * s`; `r = a EXP 2`; `s = b EXP 2`;
        `r EXP 2 + s EXP 2 = c EXP 2`] THEN
      REWRITE_TAC[LT_NZ] THEN CONV_TAC NUM_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `z = (c EXP 2) EXP 2 + n EXP 2` SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`z = m EXP 2 + n EXP 2`; `m = r EXP 2 + s EXP 2`;
        `r EXP 2 + s EXP 2 = c EXP 2`] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `c:num` LE_SQUARE_REFL) THEN
    MP_TAC(SPEC `c EXP 2` LE_SQUARE_REFL) THEN
    UNDISCH_TAC `0 < n EXP 2` THEN REWRITE_TAC[GSYM EXP_2] THEN
    ARITH_TAC) in
  REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP COPRIME_ODD_CASES) THENL
   [MAP_EVERY EXISTS_TAC [`x:num`; `y:num`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`y:num`; `x:num`] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM; ADD_SYM] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The sum of two nonzero fourth powers is not a square: by wellfounded      *)
(* induction on z, after division of x and y by their greatest common        *)
(* divisor h (then h^2 divides z).                                           *)
(* ------------------------------------------------------------------------- *)

let FERMAT_QUARTIC = prove
 (`!x y z:num. x EXP 4 + y EXP 4 = z EXP 2 ==> x = 0 \/ y = 0`,
  SUBGOAL_THEN
   `!z x y:num. ~(x = 0) /\ ~(y = 0) ==> ~(x EXP 4 + y EXP 4 = z EXP 2)`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `z:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`x:num`; `y:num`] GCD_COPRIME_EXISTS) THEN
  SPEC_TAC(`gcd(x:num,y)`,`h:num`) THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
  SUBGOAL_THEN `(h EXP 2) divides z` MP_TAC THENL
   [MATCH_MP_TAC DIVIDES_EXP2_REV THEN EXISTS_TAC `2` THEN
    REWRITE_TAC[ARITH_EQ] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[divides] THEN EXISTS_TAC `u EXP 4 + v EXP 4` THEN
    CONV_TAC NUM_RING;
    GEN_REWRITE_TAC LAND_CONV [divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num` SUBST_ALL_TAC)] THEN
  SUBGOAL_THEN `~(h = 0) /\ ~(u = 0) /\ ~(v = 0)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(u * h = 0)`; `~(v * h = 0)`] THEN
    REWRITE_TAC[MULT_EQ_0] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `u EXP 4 + v EXP 4 = w EXP 2` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(u * h) EXP 4 + (v * h) EXP 4 = (h EXP 2 * w) EXP 2`;
      `~(h = 0)`] THEN
    CONV_TAC NUM_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`u:num`; `v:num`; `w:num`] FERMAT_QUARTIC_DESCENT_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
   (X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:num`) THEN ANTS_TAC THENL
   [MP_TAC(SPECL [`1`; `h EXP 2`; `w:num`; `w:num`] LE_MULT2) THEN
    ASM_REWRITE_TAC[LE_REFL; MULT_CLAUSES; EXP_EQ_0; ARITH_EQ;
                    ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
    UNDISCH_TAC `c:num < w` THEN ARITH_TAC;
    DISCH_THEN(MP_TAC o SPECL [`a:num`; `b:num`]) THEN ASM_REWRITE_TAC[]]);;

(* The same for integers: the fourth power and the square of -n are those of *)
(* n.                                                                        *)
let FERMAT_QUARTIC_INT = prove
 (`!x y z:int. x pow 4 + y pow 4 = z pow 2 ==> x = &0 \/ y = &0`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> STRIP_ASSUME_TAC(SPEC t INT_IMAGE))
   [`x:int`; `y:int`; `z:int`] THEN
  ASM_REWRITE_TAC[INT_POW_NEG; INT_NEG_EQ_0; ARITH_EVEN] THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_ADD; INT_OF_NUM_EQ;
              FERMAT_QUARTIC]);;

(* ------------------------------------------------------------------------- *)
(* Fermat's Last Theorem for the exponent 4: a fourth power is a square.     *)
(* ------------------------------------------------------------------------- *)

let FLT4 = prove
 (`!x y z:num. x EXP 4 + y EXP 4 = z EXP 4 ==> x = 0 \/ y = 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FERMAT_QUARTIC THEN
  EXISTS_TAC `z EXP 2` THEN ASM_REWRITE_TAC[EXP_EXP] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let FLT4_INT = prove
 (`!x y z:int. x pow 4 + y pow 4 = z pow 4 ==> x = &0 \/ y = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FERMAT_QUARTIC_INT THEN
  EXISTS_TAC `(z:int) pow 2` THEN ASM_REWRITE_TAC[INT_POW_POW] THEN
  CONV_TAC NUM_REDUCE_CONV);;
