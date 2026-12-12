(* ========================================================================= *)
(* Periodic holomorphic functions on a half-plane and their expansions in    *)
(* the nome q = exp(2 pi i z / h).                                           *)
(*                                                                           *)
(* The net at_im_posinfinity is "Im z -> +oo" on the complex plane, in the   *)
(* style of at_posinfinity (EVENTUALLY_AT_IM_POSINFINITY,                    *)
(* TRIVIAL_LIMIT_AT_IM_POSINFINITY, LIM_AT_IM_POSINFINITY). A function f is  *)
(* "bounded at +i oo" if ?B. eventually (\z. norm(f z) <= B)                 *)
(* at_im_posinfinity, and "vanishes at +i oo" if (f --> Cx(&0))              *)
(* at_im_posinfinity. For limits the theorems for general nets apply; for    *)
(* eventual boundedness along any net the closure properties are those of    *)
(* Multivariate/topology.ml and Multivariate/canal.ml                        *)
(* (LIM_IMP_EVENTUALLY_BOUNDED, EVENTUALLY_BOUNDED_CONST, _EQ, _ADD, _SUB,   *)
(* _NEG, _CMUL, _COMPLEX_MUL, _COMPLEX_POW), with                            *)
(* LIM_NULL_COMPLEX_LMUL_EVENTUALLY_BOUNDED and                              *)
(* LIM_NULL_COMPLEX_RMUL_EVENTUALLY_BOUNDED for the product of a bounded and *)
(* a vanishing function.                                                     *)
(*                                                                           *)
(* Limits at +i oo can be taken along any net, or along the multiples of a   *)
(* point of the upper half-plane (LIM_AT_IM_POSINFINITY_COMPOSE,             *)
(* LIM_AT_IM_POSINFINITY_SEQUENTIALLY); for example the cotangent tends to   *)
(* -i there (LIM_CCOT_AT_IM_POSINFINITY, LIM_CCOT_IM_POS_SEQUENTIALLY,       *)
(* LIM_CCOT_IM_NEG_SEQUENTIALLY).                                            *)
(*                                                                           *)
(* The nome of period h is nome h z = cexp(2 pi i z / h). It is nonzero,     *)
(* multiplicative (NOME_ADD), entire (HAS_COMPLEX_DERIVATIVE_NOME), has      *)
(* period h (NOME_ADD_PERIOD), takes equal values exactly at points          *)
(* differing by integer multiples of h (NOME_EQ, for h other than 0), is     *)
(* carried by complex conjugation to the nome of --cnj z (NOME_CNJ), and for *)
(* h > 0 maps the half-plane {z | b < Im z} onto the punctured disc of       *)
(* radius exp(-2 pi b / h) (IMAGE_NOME_HALFPLANE), with local holomorphic    *)
(* inverses (NOME_LOCAL_INVERSE). It carries the net at_im_posinfinity to    *)
(* at(Cx(&0)) (EVENTUALLY_AT_IM_POSINFINITY_NOME,                            *)
(* LIM_AT_IM_POSINFINITY_NOME).                                              *)
(*                                                                           *)
(* Let h > 0, let f be holomorphic on {z | b < Im z} with f(z + h) = f(z),   *)
(* and write q = nome h z. Then                                              *)
(*   HOLOMORPHIC_PERIODIC_FACTORIZATION: f(z) = g(q) with g holomorphic on   *)
(*     the punctured disc (g(q) is f(z) for any z with nome h z = q; it is   *)
(*     holomorphic since the nome has local inverses);                       *)
(*   HOLOMORPHIC_PERIODIC_FACTORIZATION_BOUNDED: if f is bounded at +i oo    *)
(*     then g is holomorphic on the whole disc (removable singularity);      *)
(*   HOLOMORPHIC_PERIODIC_QSERIES, HOLOMORPHIC_PERIODIC_QCOEFFICIENT: then   *)
(*     f(z) = sum_{n >= 0} a(n) q^n on the whole half-plane, with            *)
(*     a = qcoefficient h f;                                                 *)
(*   HOLOMORPHIC_PERIODIC_QSERIES_POLE: if only q^N f(z) is bounded at       *)
(*     +i oo (a pole of order at most N), then q^N f(z) has such an          *)
(*     expansion, and so f(z) = sum_{n >= 0} a(n) q^n / q^N;                 *)
(*   HOLOMORPHIC_PERIODIC_DIV_NOME_BOUNDED: if f tends to 0 at +i oo, then   *)
(*     f(z) / q is bounded at +i oo.                                         *)
(*                                                                           *)
(* Series in the nome ("q-series"). If sum_{n >= 0} a(n) q^n converges to    *)
(* f(z) for all z with b < Im z (in HOL: the function \n. a(n) q^n "sums"    *)
(* f z on "from 0"), then (QSERIES_POWER_SERIES) f(z) = g(q) for the sum g   *)
(* of the power series on the disc of radius exp(-2 pi b / h), and           *)
(*   QSERIES_UNIQUE, QCOEFFICIENT_UNIQUE: the coefficients are determined    *)
(*     by f near +i oo (two expansions may hold on different half-planes),   *)
(*     and they are qcoefficient h f;                                        *)
(*   QSERIES_IMP_HOLOMORPHIC, QSERIES_IMP_PERIODIC, QSERIES_IMP_BOUNDED: f   *)
(*     is holomorphic on the half-plane, has period h and is bounded at      *)
(*     +i oo (so QSERIES_QCOEFFICIENT_EQ characterizes the functions with    *)
(*     an expansion);                                                        *)
(*   QSERIES_LIMIT, QSERIES_LIM_NULL, QSERIES_EQ_0: f tends to a(0) at       *)
(*     +i oo, vanishes there iff a(0) = 0, and is zero on the half-plane     *)
(*     iff all a(n) are zero;                                                *)
(*   QSERIES_ABSCONV, QSERIES_MUL: absolute convergence and the Cauchy       *)
(*     product (QSERIES_CONST, QSERIES_NOME_POW, QSERIES_TRANSLATION are     *)
(*     the expansions of constants, powers of the nome and translates);      *)
(*   QSERIES_COEFFICIENT_BOUND, QCOEFFICIENT_BOUND: Cauchy's inequality,     *)
(*     norm(a(n)) <= B exp(2 pi n y / h) if norm(f z) <= B on Im z = y;      *)
(*   QSERIES_COEFFICIENT_PATH_INTEGRAL: h a(n) is the integral of            *)
(*     f(z) / q^n over a period, linepath(w,w + Cx h);                       *)
(*   QSERIES_TAIL_BOUND: for each y > b there is a C such that               *)
(*     norm(f z - a(0)) <= C norm(q) whenever y <= Im z;                     *)
(*   QSERIES_DIV_NOME_POW: if a(n) = 0 for all n < m, then f(z) / q^m is the *)
(*     sum of the a(n + m) q^n;                                              *)
(*   QSERIES_POW_LOW, QCOEFFICIENT_POW_LOW: if a(0) = 0, the expansion of    *)
(*     f^m starts with a(1)^m q^m.                                           *)
(*                                                                           *)
(* The coefficients qcoefficient h f of functions with an expansion:         *)
(* QCOEFFICIENT_CONST, QCOEFFICIENT_NOME_POW, QCOEFFICIENT_CMUL,             *)
(* QCOEFFICIENT_NEG, QCOEFFICIENT_ADD, QCOEFFICIENT_SUB, QCOEFFICIENT_MUL    *)
(* (Cauchy product), QCOEFFICIENT_NOME_POW_MUL (shift),                      *)
(* QCOEFFICIENT_TRANSLATION, and QCOEFFICIENT_EVENTUALLY (they depend only   *)
(* on f near +i oo).                                                         *)
(*                                                                           *)
(* Series with integer coefficients. The functions that are sums of q-series *)
(* with integer coefficients on a half-plane are closed under sums,          *)
(* differences, integer multiples, products and powers (INTEGER_QSERIES_ADD, *)
(* _SUB, _CMUL, _MUL, _POW, with INTEGER_QSERIES_CONST for the integer       *)
(* constants). Their q-coefficients are integers                             *)
(* (INTEGER_QSERIES_IMP_QCOEFFICIENT), and a function that is the sum of its *)
(* q-series on the half-plane, with integers as q-coefficients, is of this   *)
(* kind (INTEGER_QCOEFFICIENT_IMP_QSERIES). A finite sum of complex numbers  *)
(* Cx x with integers x is again of this form (INTEGER_VSUM_CX).             *)
(*                                                                           *)
(* Derivatives. If f(z) is the sum of the a(n) q^n for b < Im z, then there  *)
(* f' h / (2 pi i), the derivative q d/dq with respect to the nome, is the   *)
(* sum of the n a(n) q^n (QSERIES_COMPLEX_DERIVATIVE,                        *)
(* HAS_COMPLEX_DERIVATIVE_QSERIES), so that the coefficients of f' are the   *)
(* (2 pi i n / h) a(n) (QCOEFFICIENT_COMPLEX_DERIVATIVE). The derivative of  *)
(* a function that is holomorphic on a half-plane b < Im z and bounded at    *)
(* +i oo tends to 0 at +i oo (LIM_COMPLEX_DERIVATIVE_AT_IM_POSINFINITY).     *)
(*                                                                           *)
(* Further lemmas: if f(z) is the sum of the a(n) q^n and f(z) / q^m is      *)
(* bounded at +i oo, then a(n) = 0 for all n < m                             *)
(* (QSERIES_BOUNDED_DIV_NOME_POW); and nome (&n) z pow n = nome (&1) z for n *)
(* other than 0 (NOME_POW_NUM).                                              *)
(*                                                                           *)
(* The expansion of z |-> f(d z), d > 0. If f(z) is the sum of the a(n) q^n  *)
(* for b < Im z, then f(d z) is the sum of the a(n / d) q^n over the         *)
(* multiples n of d, for b < d Im z, so that the coefficient of index n of   *)
(* f(d z) is a(n / d) if d divides n and 0 otherwise (QSERIES_DILATION,      *)
(* QCOEFFICIENT_DILATION). QSERIES_NUM_DILATION and                          *)
(* QCOEFFICIENT_NUM_DILATION are the same facts with the half-plane written  *)
(* as b / d < Im z and with the coefficients of f as qcoefficient h f.       *)
(*                                                                           *)
(* The function z |-> cnj(f(--cnj z)). It has a complex derivative where f   *)
(* has one at --cnj z (HAS_COMPLEX_DERIVATIVE_CNJ_NEG_CNJ of                 *)
(* Multivariate/canal.ml), it is bounded or has a limit at +i oo if f does   *)
(* (EVENTUALLY_BOUNDED_CNJ_AT_IM_POSINFINITY,                                *)
(* LIM_CNJ_AT_IM_POSINFINITY), and if f is the sum of a series in the nome   *)
(* then it is the sum of the series with the conjugate coefficients          *)
(* (QSERIES_CNJ, QCOEFFICIENT_CNJ).                                          *)
(*                                                                           *)
(* On the imaginary axis a series in the nome is an exponential series in t: *)
(* f(i t) - a(0) is the sum of the a(m) exp(-2 pi m t / h), m >= 1           *)
(* (QSERIES_II_CX_SUMS).                                                     *)
(* ========================================================================= *)

needs "Multivariate/cauchy.ml";;

prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The net "Im z -> +oo" on the complex plane.                               *)
(* ------------------------------------------------------------------------- *)

let at_im_posinfinity = new_definition
 `at_im_posinfinity =
    mk_net({{z:complex | b <= Im z} | b IN (:real)},{})`;;

let AT_IM_POSINFINITY,NETLIMITS_AT_IM_POSINFINITY = (CONJ_PAIR o prove)
 (`netfilter at_im_posinfinity = {{z | b <= Im z} | b IN (:real)} /\
   netlimits at_im_posinfinity = {}`,
  REWRITE_TAC[netfilter; netlimits; at_im_posinfinity; GSYM PAIR_EQ] THEN
  REWRITE_TAC[GSYM(CONJUNCT2 net_tybij)] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC; IN_UNIV] THEN
  MAP_EVERY X_GEN_TAC [`b1:real`; `b2:real`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `max b1 b2:real` THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC);;

let EVENTUALLY_AT_IM_POSINFINITY = prove
 (`!p. eventually p at_im_posinfinity <=> ?b. !z. b <= Im z ==> p z`,
  REWRITE_TAC[eventually; AT_IM_POSINFINITY; NETLIMITS_AT_IM_POSINFINITY] THEN
  REWRITE_TAC[EXISTS_IN_GSPEC] THEN
  REWRITE_TAC[SET_RULE `~({(f:A->B) x | x IN (:A)} = {})`] THEN
  REWRITE_TAC[IN_ELIM_THM; DIFF_EMPTY; IN_UNIV]);;

let EVENTUALLY_AT_IM_POSINFINITY_LT = prove
 (`!p. eventually p at_im_posinfinity <=> ?b. !z. b < Im z ==> p z`,
  GEN_TAC THEN REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY] THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_TAC `b:real`) THENL
   [EXISTS_TAC `b:real`; EXISTS_TAC `(b:real) + &1`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REAL_ARITH_TAC);;

let TRIVIAL_LIMIT_AT_IM_POSINFINITY = prove
 (`~(trivial_limit at_im_posinfinity)`,
  REWRITE_TAC[trivial_limit; EVENTUALLY_AT_IM_POSINFINITY] THEN
  REWRITE_TAC[NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP] THEN
  X_GEN_TAC `b:real` THEN EXISTS_TAC `ii * Cx b` THEN
  REWRITE_TAC[IM_MUL_II; RE_CX; REAL_LE_REFL]);;

let LIM_AT_IM_POSINFINITY = prove
 (`!f:complex->real^N l.
        (f --> l) at_im_posinfinity <=>
        !e. &0 < e ==> ?b. !z. b <= Im z ==> dist(f z,l) < e`,
  REWRITE_TAC[tendsto; EVENTUALLY_AT_IM_POSINFINITY]);;

(* ------------------------------------------------------------------------- *)
(* The nome q = exp(2 pi i z / h) of period h: algebraic properties.         *)
(* ------------------------------------------------------------------------- *)

let nome = new_definition
 `nome h z = cexp(Cx(&2) * Cx pi * ii * z / Cx h)`;;

let NOME_NZ = prove
 (`!h z. ~(nome h z = Cx(&0))`,
  REWRITE_TAC[nome; CEXP_NZ]);;

let NORM_NOME = prove
 (`!h z. norm(nome h z) = exp(--(&2 * pi * Im z / h))`,
  REWRITE_TAC[nome; NORM_CEXP] THEN REPEAT GEN_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[RE_MUL_CX; RE_MUL_II; IM_DIV_CX] THEN REAL_ARITH_TAC);;

let NOME_0 = prove
 (`!h. nome h (Cx(&0)) = Cx(&1)`,
  REWRITE_TAC[nome; complex_div; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
              CEXP_0]);;

let NOME_ADD = prove
 (`!h w z. nome h (w + z) = nome h w * nome h z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nome; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let NOME_NEG = prove
 (`!h z. nome h (--z) = inv(nome h z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nome; GSYM CEXP_NEG] THEN AP_TERM_TAC THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let NOME_SUB = prove
 (`!h w z. nome h (w - z) = nome h w / nome h z`,
  REWRITE_TAC[complex_sub; complex_div; NOME_ADD; NOME_NEG]);;

let NOME_POW = prove
 (`!h z n. nome h z pow n = nome h (Cx(&n) * z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nome; GSYM CEXP_N] THEN AP_TERM_TAC THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let NOME_CNJ = prove
 (`!h z. cnj(nome h z) = nome h (--cnj z)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[nome; CNJ_CEXP; CNJ_DIV; CNJ_MUL; CNJ_CX; CNJ_II] THEN
  AP_TERM_TAC THEN REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let NOME_II_CX = prove
 (`!h y. nome h (ii * Cx y) = Cx(exp(--(&2 * pi * y / h)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nome; CX_EXP] THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_NEG; CX_MUL; CX_DIV; complex_div] THEN
  CONV_TAC COMPLEX_RING);;

let NOME_EQ = prove
 (`!h w z. ~(h = &0)
           ==> (nome h w = nome h z <=>
                ?n. integer n /\ w = z + Cx(n * h))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nome; CEXP_EQ] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
  MP_TAC PI_NZ THEN UNDISCH_TAC `~(h = &0)` THEN
  REWRITE_TAC[GSYM CX_INJ; CX_MUL] THEN CONV_TAC COMPLEX_FIELD);;

let NOME_EQ_1 = prove
 (`!h z. ~(h = &0)
         ==> (nome h z = Cx(&1) <=> ?n. integer n /\ z = Cx(n * h))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:complex`; `Cx(&0)`] NOME_EQ) THEN
  ASM_REWRITE_TAC[NOME_0; COMPLEX_ADD_LID]);;

let NOME_ADD_INTEGER_PERIOD = prove
 (`!h z n. integer n ==> nome h (z + Cx(n * h)) = nome h z`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `h = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_RZERO; COMPLEX_ADD_RID];
    ASM_SIMP_TAC[NOME_EQ] THEN EXISTS_TAC `n:real` THEN ASM_REWRITE_TAC[]]);;

let NOME_ADD_PERIOD = prove
 (`!h z. nome h (z + Cx h) = nome h z`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:complex`; `&1:real`] NOME_ADD_INTEGER_PERIOD) THEN
  REWRITE_TAC[INTEGER_CLOSED; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The nome as a holomorphic map: derivative, modulus, image, behaviour at   *)
(* +i oo and local inverses.                                                 *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_NOME = prove
 (`!h z. (nome h has_complex_derivative
          (Cx(&2) * Cx pi * ii / Cx h * nome h z)) (at z)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `nome h = \z. cexp((Cx(&2) * Cx pi * ii / Cx h) * z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; nome] THEN GEN_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
    COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING]);;

let COMPLEX_DIFFERENTIABLE_AT_NOME = prove
 (`!h z. nome h complex_differentiable at z`,
  REWRITE_TAC[complex_differentiable] THEN
  MESON_TAC[HAS_COMPLEX_DERIVATIVE_NOME]);;

let HOLOMORPHIC_ON_NOME = prove
 (`!h s. nome h holomorphic_on s`,
  REWRITE_TAC[holomorphic_on] THEN
  MESON_TAC[HAS_COMPLEX_DERIVATIVE_NOME; HAS_COMPLEX_DERIVATIVE_AT_WITHIN]);;

let CONTINUOUS_AT_NOME = prove
 (`!h z. nome h continuous at z`,
  SIMP_TAC[COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT;
           COMPLEX_DIFFERENTIABLE_AT_NOME]);;

let CONTINUOUS_ON_NOME = prove
 (`!h s. nome h continuous_on s`,
  SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; HOLOMORPHIC_ON_NOME]);;

let NORM_NOME_LT = prove
 (`!h b z. &0 < h
           ==> (norm(nome h z) < exp(--(&2 * pi * b / h)) <=> b < Im z)`,
  SIMP_TAC[NORM_NOME; REAL_EXP_MONO_LT; REAL_LT_NEG2; REAL_LT_LMUL_EQ;
           REAL_LT_DIV2_EQ; PI_POS; REAL_OF_NUM_LT; ARITH]);;

let NORM_NOME_LT_1 = prove
 (`!h z. &0 < h ==> (norm(nome h z) < &1 <=> &0 < Im z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `&0:real`; `z:complex`] NORM_NOME_LT) THEN
  ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_NEG_0;
                  REAL_EXP_0]);;

let NORM_NOME_LE = prove
 (`!h b z. &0 < h
           ==> (norm(nome h z) <= exp(--(&2 * pi * b / h)) <=> b <= Im z)`,
  SIMP_TAC[NORM_NOME; REAL_EXP_MONO_LE; REAL_LE_NEG2; REAL_LE_LMUL_EQ;
           REAL_LE_DIV2_EQ; PI_POS; REAL_OF_NUM_LT; ARITH]);;

let NORM_NOME_EQ = prove
 (`!h y z. ~(h = &0)
           ==> (norm(nome h z) = exp(--(&2 * pi * y / h)) <=> Im z = y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_NOME; REAL_EXP_INJ; REAL_EQ_NEG2] THEN
  MP_TAC PI_POS THEN UNDISCH_TAC `~(h = &0)` THEN CONV_TAC REAL_FIELD);;

let NOME_IN_BALL = prove
 (`!h b z. &0 < h
           ==> (nome h z IN ball(Cx(&0),exp(--(&2 * pi * b / h))) <=>
                b < Im z)`,
  SIMP_TAC[COMPLEX_IN_BALL_0; NORM_NOME_LT]);;

let NOME_CLOG = prove
 (`!h q. ~(h = &0) /\ ~(q = Cx(&0))
         ==> nome h (Cx h * clog q / (Cx(&2) * Cx pi * ii)) = q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nome] THEN
  SUBGOAL_THEN
   `Cx(&2) * Cx pi * ii * (Cx h * clog q / (Cx(&2) * Cx pi * ii)) / Cx h =
    clog q`
  SUBST1_TAC THENL
   [MP_TAC PI_NZ THEN UNDISCH_TAC `~(h = &0)` THEN
    REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD;
    ASM_SIMP_TAC[CEXP_CLOG]]);;

let NOME_SURJ = prove
 (`!h q y. ~(h = &0) /\ norm q = exp(--(&2 * pi * y / h))
           ==> ?z. Im z = y /\ nome h z = q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM COMPLEX_NORM_ZERO; REAL_EXP_NZ]; ALL_TAC] THEN
  EXISTS_TAC `Cx h * clog q / (Cx(&2) * Cx pi * ii)` THEN
  MP_TAC(SPECL [`h:real`; `y:real`;
                `Cx h * clog q / (Cx(&2) * Cx pi * ii)`] NORM_NOME_EQ) THEN
  ASM_SIMP_TAC[NOME_CLOG]);;

let NOME_SURJ_BALL = prove
 (`!h b q. &0 < h /\ q IN ball(Cx(&0),exp(--(&2 * pi * b / h))) /\
           ~(q = Cx(&0))
           ==> ?z. b < Im z /\ nome h z = q`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `Cx h * clog q / (Cx(&2) * Cx pi * ii)` THEN
  MP_TAC(SPECL [`h:real`; `b:real`;
                `Cx h * clog q / (Cx(&2) * Cx pi * ii)`] NOME_IN_BALL) THEN
  ASM_SIMP_TAC[NOME_CLOG; REAL_LT_IMP_NZ]);;

let IMAGE_NOME_HALFPLANE = prove
 (`!h b. &0 < h
         ==> IMAGE (nome h) {z | b < Im z} =
             ball(Cx(&0),exp(--(&2 * pi * b / h))) DELETE Cx(&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_DELETE; IN_IMAGE] THEN
  ASM_SIMP_TAC[NOME_IN_BALL; NOME_NZ] THEN
  ASM_SMT_TAC[NOME_SURJ_BALL]);;

let EVENTUALLY_AT_IM_POSINFINITY_NOME = prove
 (`!h p. &0 < h
         ==> (eventually (\z. p(nome h z)) at_im_posinfinity <=>
              eventually p (at(Cx(&0))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY_LT; EVENTUALLY_AT] THEN
  REWRITE_TAC[dist; COMPLEX_SUB_RZERO; COMPLEX_NORM_NZ] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
    EXISTS_TAC `exp(--(&2 * pi * b / h))` THEN
    REWRITE_TAC[REAL_EXP_POS_LT; GSYM COMPLEX_IN_BALL_0] THEN
    ASM_SMT_TAC[NOME_SURJ_BALL];
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `--(h * log d / (&2 * pi))` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[NOME_NZ] THEN
    SUBGOAL_THEN `d = exp(--(&2 * pi * --(h * log d / (&2 * pi)) / h))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `--(&2 * pi * --(h * log d / (&2 * pi)) / h) = log d`
      SUBST1_TAC THENL
       [MP_TAC PI_POS THEN UNDISCH_TAC `&0 < h` THEN CONV_TAC REAL_FIELD;
        ASM_SIMP_TAC[EXP_LOG]];
      ASM_SIMP_TAC[NORM_NOME_LT]]]);;

let LIM_AT_IM_POSINFINITY_NOME = prove
 (`!h (g:complex->real^N) l.
        &0 < h
        ==> (((\z. g(nome h z)) --> l) at_im_posinfinity <=>
             (g --> l) (at(Cx(&0))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tendsto] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`h:real`; `\q. dist((g:complex->real^N) q,l) < e`]
    EVENTUALLY_AT_IM_POSINFINITY_NOME) THEN
  ASM_REWRITE_TAC[]);;

let LIM_NOME_AT_IM_POSINFINITY = prove
 (`!h. &0 < h ==> (nome h --> Cx(&0)) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `\q:complex. q`; `Cx(&0)`]
    LIM_AT_IM_POSINFINITY_NOME) THEN
  ASM_REWRITE_TAC[LIM_AT_ID; ETA_AX]);;

let NOME_LOCAL_INVERSE = prove
 (`!h z. ~(h = &0)
         ==> ?l. l holomorphic_on ball(nome h z,norm(nome h z)) /\
                 l(nome h z) = z /\
                 !q. q IN ball(nome h z,norm(nome h z)) ==> nome h (l q) = q`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `q0 = nome h z` THEN
  SUBGOAL_THEN `~(q0 = Cx(&0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[NOME_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `!q. q IN ball(q0,norm q0) ==> &0 < Re(q / q0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_BALL; dist] THEN X_GEN_TAC `q:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `norm(q / q0 - Cx(&1)) < &1` MP_TAC THENL
     [SUBGOAL_THEN `q / q0 - Cx(&1) = --((q0 - q) / q0)` SUBST1_TAC THENL
       [UNDISCH_TAC `~(q0 = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
        ASM_SIMP_TAC[NORM_NEG; COMPLEX_NORM_DIV; REAL_LT_LDIV_EQ;
                     COMPLEX_NORM_NZ; REAL_MUL_LID]];
      MP_TAC(SPEC `q / q0 - Cx(&1)` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[RE_SUB; RE_CX] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `\q. z + Cx h * clog(q / q0) / (Cx(&2) * Cx pi * ii)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_BALL; GSYM complex_differentiable] THEN
    X_GEN_TAC `q:complex` THEN DISCH_TAC THEN
    COMPLEX_DIFFERENTIABLE_TAC THEN ASM_SIMP_TAC[CX_2PII_NZ];
    ASM_SIMP_TAC[COMPLEX_DIV_REFL; CLOG_1] THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                COMPLEX_ADD_RID];
    X_GEN_TAC `q:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(q / q0 = Cx(&0))` ASSUME_TAC THENL
     [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `q:complex`) THEN
      ASM_REWRITE_TAC[RE_CX; REAL_LT_REFL];
      ASM_SIMP_TAC[NOME_ADD; NOME_CLOG; COMPLEX_DIV_LMUL]]]);;

(* ------------------------------------------------------------------------- *)
(* Periodic functions on a half-plane are functions of the nome, and the     *)
(* holomorphic ones are holomorphic functions of the nome.                   *)
(* ------------------------------------------------------------------------- *)

let PERIODIC_INTEGER_MULTIPLE_HALFPLANE = prove
 (`!(f:complex->A) h b.
        (!z. b < Im z ==> f(z + Cx h) = f z)
        ==> !n z. integer n /\ b < Im z ==> f(z + Cx(n * h)) = f z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!m z. b < Im z ==> (f:complex->A)(z + Cx(&m * h)) = f z`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[REAL_MUL_LZERO; COMPLEX_ADD_RID] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z + Cx(&m * h)`) THEN
    ASM_REWRITE_TAC[IM_ADD; IM_CX; REAL_ADD_RID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD; CX_MUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:real`; `z:complex`] THEN
  REWRITE_TAC[INTEGER_CASES] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)) ASSUME_TAC) THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `z + Cx(-- &m * h)`]) THEN
  ASM_REWRITE_TAC[IM_ADD; IM_CX; REAL_ADD_RID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_MUL; CX_NEG] THEN CONV_TAC COMPLEX_RING);;

let PERIODIC_NOME_EQ = prove
 (`!(f:complex->A) h b w z.
        ~(h = &0) /\ (!z. b < Im z ==> f(z + Cx h) = f z) /\
        b < Im z /\ nome h w = nome h z
        ==> f w = f z`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `nome h w = nome h z` THEN
  ASM_SIMP_TAC[NOME_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:real`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`f:complex->A`; `h:real`; `b:real`]
    PERIODIC_INTEGER_MULTIPLE_HALFPLANE) THEN
  ASM_SIMP_TAC[]);;

let HOLOMORPHIC_PERIODIC_FACTORIZATION = prove
 (`!h f b.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z)
        ==> ?g. g holomorphic_on
                (ball(Cx(&0),exp(--(&2 * pi * b / h))) DELETE Cx(&0)) /\
                !z. b < Im z ==> f z = g(nome h z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `b:real`] NOME_SURJ_BALL) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
   [RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `l:complex->complex`) THEN
  EXISTS_TAC `\q. (f:complex->complex)((l:complex->complex) q)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!w z. b < Im z /\ nome h w = nome h z ==> (f:complex->complex) w = f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PERIODIC_NOME_EQ THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `b:real`] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[NOME_IN_BALL; NOME_NZ]] THEN
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_DELETE; OPEN_BALL; IN_DELETE;
           GSYM complex_differentiable] THEN
  X_GEN_TAC `q0:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?z0. b < Im z0 /\ nome h z0 = q0`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `z0:complex`] NOME_LOCAL_INVERSE) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!q. q IN ball(q0:complex,norm q0) /\
        q IN ball(Cx(&0),exp(--(&2 * pi * b / h)))
        ==> b < Im((m:complex->complex) q) /\
            (f:complex->complex)(l q) = f(m q)`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:complex` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`h:real`; `b:real`; `(m:complex->complex) q`]
        NOME_IN_BALL) THEN
      ASM_SIMP_TAC[];
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `~(q = Cx(&0))` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `Cx(&0) IN ball(q0,norm q0)` THEN
        REWRITE_TAC[IN_BALL; dist; COMPLEX_SUB_RZERO; REAL_LT_REFL];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
  EXISTS_TAC
   `ball(q0,norm q0) INTER ball(Cx(&0),exp(--(&2 * pi * b / h)))` THEN
  ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL; IN_INTER; CENTRE_IN_BALL;
               COMPLEX_NORM_NZ] THEN
  MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
  EXISTS_TAC `(f:complex->complex) o (m:complex->complex)` THEN
  ASM_SIMP_TAC[IN_INTER; o_THM] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
  EXISTS_TAC `{z | b < Im z}` THEN
  ASM_SIMP_TAC[IN_ELIM_THM; IN_INTER] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
  EXISTS_TAC `ball(q0:complex,norm q0)` THEN
  ASM_REWRITE_TAC[INTER_SUBSET]);;

let HOLOMORPHIC_PERIODIC_FACTORIZATION_BOUNDED = prove
 (`!h f b.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z) /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> ?g. g holomorphic_on ball(Cx(&0),exp(--(&2 * pi * b / h))) /\
                !z. b < Im z ==> f z = g(nome h z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `f:complex->complex`; `b:real`]
    HOLOMORPHIC_PERIODIC_FACTORIZATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`g:complex->complex`; `Cx(&0)`;
                 `ball(Cx(&0),exp(--(&2 * pi * b / h)))`]
    HOLOMORPHIC_ON_EXTEND_BOUNDED) THEN
  ASM_SIMP_TAC[INTERIOR_OPEN; OPEN_BALL; CENTRE_IN_BALL; REAL_EXP_POS_LT] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [EXISTS_TAC `B:real` THEN
    MP_TAC(ISPECL [`h:real`; `\q. norm((g:complex->complex) q) <= B`]
      EVENTUALLY_AT_IM_POSINFINITY_NOME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `eventually (\z. norm((f:complex->complex) z) <= B)
                 at_im_posinfinity` THEN
    REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY_LT] THEN
    DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN EXISTS_TAC `max b c:real` THEN
    REWRITE_TAC[REAL_MAX_LT] THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `g':complex->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `g':complex->complex` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_DELETE; NOME_IN_BALL; NOME_NZ]]);;

let HOLOMORPHIC_PERIODIC_QSERIES = prove
 (`!h f b.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z) /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> ?a. !z. b < Im z
                    ==> ((\n. a n * nome h z pow n) sums f z) (from 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC o
    MATCH_MP HOLOMORPHIC_PERIODIC_FACTORIZATION_BOUNDED) THEN
  EXISTS_TAC `\n. higher_complex_derivative n g (Cx(&0)) / Cx(&(FACT n))` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`g:complex->complex`; `Cx(&0)`; `nome h z`;
                 `exp(--(&2 * pi * b / h))`] HOLOMORPHIC_POWER_SERIES) THEN
  ASM_SIMP_TAC[NOME_IN_BALL; COMPLEX_SUB_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Series in the nome ("q-series") are power series on a disc; uniqueness    *)
(* of the coefficients.                                                      *)
(* ------------------------------------------------------------------------- *)

let QSERIES_POWER_SERIES = prove
 (`!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> ?g. g holomorphic_on ball(Cx(&0),exp(--(&2 * pi * b / h))) /\
                (!q. q IN ball(Cx(&0),exp(--(&2 * pi * b / h)))
                     ==> ((\n. a n * q pow n) sums g q) (from 0)) /\
                (!n. higher_complex_derivative n g (Cx(&0)) /
                     Cx(&(FACT n)) = a n) /\
                (!z. b < Im z ==> f z = g(nome h z))`,
  let lemma = prove
   (`!a:num->complex. ((\n. a n * Cx(&0) pow n) sums a 0) (from 0)`,
    GEN_TAC THEN MATCH_MP_TAC SERIES_VSUM THEN EXISTS_TAC `{0}` THEN
    SIMP_TAC[FINITE_SING; SING_SUBSET; IN_FROM; LE_0; IN_SING; VSUM_SING;
             COMPLEX_POW_ZERO; COMPLEX_MUL_RZERO; COMPLEX_MUL_RID;
             COMPLEX_VEC_0]) in
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\q. infsum (from 0) (\n. (a:num->complex) n * q pow n)` THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `q /\ (q ==> p) /\ (q ==> r) /\ s ==> p /\ q /\ r /\ s`) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `q:complex` THEN DISCH_TAC THEN REWRITE_TAC[SUMS_INFSUM] THEN
    ASM_CASES_TAC `q = Cx(&0)` THENL
     [ASM_REWRITE_TAC[summable] THEN MESON_TAC[lemma];
      MP_TAC(SPECL [`h:real`; `b:real`; `q:complex`] NOME_SURJ_BALL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:complex`
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
      REWRITE_TAC[summable] THEN EXISTS_TAC `(f:complex->complex) z` THEN
      ASM_SIMP_TAC[]];
    DISCH_TAC THEN MATCH_MP_TAC POWER_SERIES_HOLOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`a:num->complex`; `from 0`] THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_RZERO];
    DISCH_TAC THEN X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC(INST [`from 0`,`k:num->bool`]
      HIGHER_COMPLEX_DERIVATIVE_POWER_SERIES) THEN
    EXISTS_TAC `exp(--(&2 * pi * b / h))` THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT; IN_FROM; LE_0; dist; COMPLEX_SUB_RZERO;
                    GSYM COMPLEX_IN_BALL_0];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INFSUM_UNIQUE THEN ASM_SIMP_TAC[]]);;

let QSERIES_UNIQUE = prove
 (`!h f a a' b b'.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. b' < Im z ==> ((\n. a' n * nome h z pow n) sums f z) (from 0))
        ==> a = a'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `a:num->complex`; `b:real`]
    QSERIES_POWER_SERIES) THEN
  MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `a':num->complex`; `b':real`]
    QSERIES_POWER_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':complex->complex` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  MP_TAC(ISPECL
   [`g:complex->complex`; `g':complex->complex`;
    `a:num->complex`; `a':num->complex`; `from 0`;
    `exp(--(&2 * pi * b / h))`; `exp(--(&2 * pi * b' / h))`;
    `ball(Cx(&0),exp(--(&2 * pi * max b b' / h))) DELETE Cx(&0)`;
    `Cx(&0)`] POWER_SERIES_UNIQUE) THEN
  ASM_REWRITE_TAC[IN_FROM; LE_0; REAL_EXP_POS_LT; COMPLEX_SUB_RZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `q:complex` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `max b b':real`; `q:complex`] NOME_SURJ_BALL) THEN
    ASM_REWRITE_TAC[REAL_MAX_LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
    UNDISCH_THEN `nome h z = q` (SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS `(f:complex->complex) z` THEN
    CONJ_TAC THENL [CONV_TAC SYM_CONV; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LIMPT_DELETE; LIMPT_BALL; CENTRE_IN_CBALL; REAL_EXP_POS_LT;
                REAL_EXP_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of the expansion of f in the nome of period h.           *)
(* ------------------------------------------------------------------------- *)

let qcoefficient = new_definition
 `qcoefficient h (f:complex->complex) =
    @a. ?b. !z. b < Im z
                ==> ((\n. a n * nome h z pow n) sums f z) (from 0)`;;

let QCOEFFICIENT_UNIQUE = prove
 (`!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> qcoefficient h f = a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?c. !z. c < Im z
            ==> ((\n. qcoefficient h f n * nome h z pow n) sums f z) (from 0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[qcoefficient] THEN CONV_TAC SELECT_CONV THEN
    MAP_EVERY EXISTS_TAC [`a:num->complex`; `b:real`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC QSERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`h:real`; `f:complex->complex`; `c:real`; `b:real`] THEN
    ASM_REWRITE_TAC[]]);;

let QSERIES_QCOEFFICIENT = prove
 (`!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !z. b < Im z
                ==> ((\n. qcoefficient h f n * nome h z pow n) sums f z)
                    (from 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP QCOEFFICIENT_UNIQUE) THEN
  ASM_REWRITE_TAC[]);;

let HOLOMORPHIC_PERIODIC_QCOEFFICIENT = prove
 (`!h f b.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z) /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> !z. b < Im z
                ==> ((\n. qcoefficient h f n * nome h z pow n) sums f z)
                    (from 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `a:num->complex` o
    MATCH_MP HOLOMORPHIC_PERIODIC_QSERIES) THEN
  MATCH_MP_TAC QSERIES_QCOEFFICIENT THEN EXISTS_TAC `a:num->complex` THEN
  ASM_REWRITE_TAC[]);;

let QCOEFFICIENT_EVENTUALLY = prove
 (`!h f g. eventually (\z. f z = g z) at_im_posinfinity
           ==> qcoefficient h f = qcoefficient h g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY_LT] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN REWRITE_TAC[qcoefficient] THEN
  AP_TERM_TAC THEN ABS_TAC THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `max b c:real` THEN
  REWRITE_TAC[REAL_MAX_LT] THEN X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`)) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Behaviour at +i oo, and the converse of the expansion theorem.            *)
(* ------------------------------------------------------------------------- *)

let QSERIES_LIMIT = prove
 (`!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> (f --> a 0) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `a:num->complex`; `b:real`]
    QSERIES_POWER_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\z. (g:complex->complex)(nome h z)` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY_LT] THEN
    EXISTS_TAC `b:real` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LIM_AT_IM_POSINFINITY_NOME] THEN
  SUBGOAL_THEN `(a:num->complex) 0 = g(Cx(&0))` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0` o
      check (is_eq o snd o strip_forall o concl)) THEN
    REWRITE_TAC[higher_complex_derivative; FACT; COMPLEX_DIV_1] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CONTINUOUS_AT] THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
  EXISTS_TAC `ball(Cx(&0),exp(--(&2 * pi * b / h)))` THEN
  ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL; REAL_EXP_POS_LT]);;

let QSERIES_LIM_NULL = prove
 (`!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> ((f --> Cx(&0)) at_im_posinfinity <=> a 0 = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP QSERIES_LIMIT) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC(ISPEC `at_im_posinfinity` LIM_UNIQUE) THEN
    EXISTS_TAC `f:complex->complex` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT_IM_POSINFINITY];
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]]);;

let QSERIES_EQ_0 = prove
 (`!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> ((!z. b < Im z ==> f z = Cx(&0)) <=> !n. a n = Cx(&0))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`h:real`; `f:complex->complex`; `a:num->complex`; `\n:num. Cx(&0)`;
      `b:real`; `b:real`] QSERIES_UNIQUE) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; FUN_EQ_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0; SERIES_0];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`\n. (a:num->complex) n * nome h z pow n`; `from 0`] THEN
    ASM_SIMP_TAC[] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0; SERIES_0]]);;

let QSERIES_IMP_HOLOMORPHIC = prove
 (`!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> f holomorphic_on {z | b < Im z}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `a:num->complex`; `b:real`]
    QSERIES_POWER_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
  EXISTS_TAC `(g:complex->complex) o nome h` THEN
  ASM_SIMP_TAC[IN_ELIM_THM; o_THM] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
  EXISTS_TAC `ball(Cx(&0),exp(--(&2 * pi * b / h)))` THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_NOME; NOME_IN_BALL; IN_ELIM_THM]);;

let QSERIES_IMP_PERIODIC = prove
 (`!h f a b.
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !z. b < Im z ==> f(z + Cx h) = f z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`\n. (a:num->complex) n * nome h z pow n`; `from 0`] THEN
  ASM_SIMP_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `z + Cx h`) THEN
  ASM_SIMP_TAC[NOME_ADD_PERIOD; IM_ADD; IM_CX; REAL_ADD_RID]);;

let QSERIES_IMP_BOUNDED = prove
 (`!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> ?B. eventually (\z. norm(f z) <= B) at_im_posinfinity`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP QSERIES_LIMIT) THEN
  REWRITE_TAC[LIM_IMP_EVENTUALLY_BOUNDED]);;

let QSERIES_QCOEFFICIENT_EQ = prove
 (`!h f b.
        &0 < h
        ==> ((!z. b < Im z
                  ==> ((\n. qcoefficient h f n * nome h z pow n) sums f z)
                      (from 0)) <=>
             f holomorphic_on {z | b < Im z} /\
             (!z. b < Im z ==> f(z + Cx h) = f z) /\
             (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC QSERIES_IMP_HOLOMORPHIC THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `qcoefficient h f`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC QSERIES_IMP_PERIODIC THEN
      EXISTS_TAC `qcoefficient h f` THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
      MATCH_MP_TAC QSERIES_IMP_BOUNDED THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `qcoefficient h f`; `b:real`] THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_PERIODIC_QCOEFFICIENT THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[]]);;

let HOLOMORPHIC_PERIODIC_LIMIT = prove
 (`!h f b.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z) /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> (f --> qcoefficient h f 0) at_im_posinfinity`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC QSERIES_LIMIT THEN
  MAP_EVERY EXISTS_TAC [`h:real`; `b:real`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HOLOMORPHIC_PERIODIC_QCOEFFICIENT THEN ASM_REWRITE_TAC[]);;

let HOLOMORPHIC_PERIODIC_LIM_NULL = prove
 (`!h f b.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z) /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> ((f --> Cx(&0)) at_im_posinfinity <=>
             qcoefficient h f 0 = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC QSERIES_LIM_NULL THEN
  MAP_EVERY EXISTS_TAC [`h:real`; `b:real`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HOLOMORPHIC_PERIODIC_QCOEFFICIENT THEN ASM_REWRITE_TAC[]);;

let HOLOMORPHIC_PERIODIC_EQ_0 = prove
 (`!h f b.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z) /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> ((!z. b < Im z ==> f z = Cx(&0)) <=>
             !n. qcoefficient h f n = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC QSERIES_EQ_0 THEN
  EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HOLOMORPHIC_PERIODIC_QCOEFFICIENT THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Algebra of the coefficients. The hypotheses say that the functions have   *)
(* expansions, with any coefficients and on any half-planes.                 *)
(* ------------------------------------------------------------------------- *)

let QSERIES_NOME_POW = prove
 (`!h k z. ((\n. (if n = k then Cx(&1) else Cx(&0)) * nome h z pow n) sums
            nome h z pow k) (from 0)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SERIES_VSUM THEN EXISTS_TAC `{k:num}` THEN
  SIMP_TAC[FINITE_SING; SING_SUBSET; IN_FROM; LE_0; IN_SING; VSUM_SING;
           COMPLEX_MUL_LZERO; COMPLEX_VEC_0; COMPLEX_MUL_LID]);;

let QSERIES_CONST = prove
 (`!h c z. ((\n. (if n = 0 then c else Cx(&0)) * nome h z pow n) sums c)
           (from 0)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SERIES_VSUM THEN EXISTS_TAC `{0}` THEN
  SIMP_TAC[FINITE_SING; SING_SUBSET; IN_FROM; LE_0; IN_SING; VSUM_SING;
           COMPLEX_MUL_LZERO; COMPLEX_VEC_0; complex_pow; COMPLEX_MUL_RID]);;

let QCOEFFICIENT_NOME_POW = prove
 (`!h k n. &0 < h
           ==> qcoefficient h (\z. nome h z pow k) n =
               if n = k then Cx(&1) else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `qcoefficient h (\z. nome h z pow k) =
    \n. if n = k then Cx(&1) else Cx(&0)`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC `&0:real` THEN
  ASM_REWRITE_TAC[QSERIES_NOME_POW]);;

let QCOEFFICIENT_CONST = prove
 (`!h c n. &0 < h
           ==> qcoefficient h (\z. c) n = if n = 0 then c else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `qcoefficient h (\z. c) = \n. if n = 0 then c else Cx(&0)`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC `&0:real` THEN
  ASM_REWRITE_TAC[QSERIES_CONST]);;

let QCOEFFICIENT_CMUL = prove
 (`!h c f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !n. qcoefficient h (\z. c * f z) n = c * qcoefficient h f n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `qcoefficient h f = a /\ qcoefficient h (\z. c * f z) = \n. c * a n`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC `b:real` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[]);;

let QCOEFFICIENT_NEG = prove
 (`!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !n. qcoefficient h (\z. --(f z)) n = --(qcoefficient h f n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `qcoefficient h f = a /\ qcoefficient h (\z. --(f z)) = \n. --(a n)`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC `b:real` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_LNEG] THEN
  MATCH_MP_TAC SERIES_NEG THEN ASM_SIMP_TAC[]);;

let QCOEFFICIENT_ADD = prove
 (`!h f g a a' b b'.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. b' < Im z ==> ((\n. a' n * nome h z pow n) sums g z) (from 0))
        ==> !n. qcoefficient h (\z. f z + g z) n =
                qcoefficient h f n + qcoefficient h g n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `qcoefficient h f = a /\ qcoefficient h g = a' /\
    qcoefficient h (\z. f z + g z) = \n. a n + a' n`
   (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_UNIQUE THENL
   [EXISTS_TAC `b:real`; EXISTS_TAC `b':real`; EXISTS_TAC `max b b':real`] THEN
  ASM_REWRITE_TAC[REAL_MAX_LT] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_ADD_RDISTRIB] THEN MATCH_MP_TAC SERIES_ADD THEN
  ASM_SIMP_TAC[]);;

let QCOEFFICIENT_SUB = prove
 (`!h f g a a' b b'.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. b' < Im z ==> ((\n. a' n * nome h z pow n) sums g z) (from 0))
        ==> !n. qcoefficient h (\z. f z - g z) n =
                qcoefficient h f n - qcoefficient h g n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `qcoefficient h f = a /\ qcoefficient h g = a' /\
    qcoefficient h (\z. f z - g z) = \n. a n - a' n`
   (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_UNIQUE THENL
   [EXISTS_TAC `b:real`; EXISTS_TAC `b':real`; EXISTS_TAC `max b b':real`] THEN
  ASM_REWRITE_TAC[REAL_MAX_LT] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN MATCH_MP_TAC SERIES_SUB THEN
  ASM_SIMP_TAC[]);;

let QSERIES_ABSCONV = prove
 (`!h f a b z.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        b < Im z
        ==> summable (from 0) (\n. lift(norm(a n * nome h z pow n)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `a:num->complex`; `b:real`]
    QSERIES_POWER_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `r = exp(--(&2 * pi * b / h))` THEN
  SUBGOAL_THEN `norm(nome h z) < r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_SIMP_TAC[NORM_NOME_LT]; ALL_TAC] THEN
  ABBREV_TAC `w = Cx((norm(nome h z) + r) / &2)` THEN
  SUBGOAL_THEN `norm(nome h z) < norm(w:complex) /\ norm(w:complex) < r`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[COMPLEX_NORM_CX] THEN
    MP_TAC(ISPEC `nome h z` NORM_POS_LE) THEN
    UNDISCH_TAC `norm(nome h z) < r` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:num->complex`; `from 0`; `nome h z`; `w:complex`]
    POWER_SERIES_CONV_IMP_ABSCONV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[summable] THEN EXISTS_TAC `(g:complex->complex) w` THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[COMPLEX_IN_BALL_0];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `real_summable (from 0) (\n. norm((a:num->complex) n * nome h z pow n))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_SUMMABLE_COMPLEX; o_DEF];
    REWRITE_TAC[REAL_SUMMABLE; o_DEF]]);;

let QSERIES_MUL = prove
 (`!h f g a a' b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. b < Im z ==> ((\n. a' n * nome h z pow n) sums g z) (from 0))
        ==> !z. b < Im z
                ==> ((\n. vsum(0..n) (\i. a i * a' (n - i)) * nome h z pow n)
                     sums f z * g z) (from 0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC
   `\n. vsum(0..n)
          (\i. ((a:num->complex) i * nome h z pow i) *
               ((a':num->complex)(n - i) * nome h z pow (n - i)))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `nome h z pow n = nome h z pow i * nome h z pow (n - i)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `i <= n:num` THEN ARITH_TAC;
      CONV_TAC COMPLEX_RING];
    MP_TAC(ISPECL [`\n. (a:num->complex) n * nome h z pow n`;
                   `\n. (a':num->complex) n * nome h z pow n`;
                   `(f:complex->complex) z`; `(g:complex->complex) z`]
      SERIES_COMPLEX_MUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN DISJ1_TAC THEN MATCH_MP_TAC QSERIES_ABSCONV THEN
    MAP_EVERY EXISTS_TAC [`f:complex->complex`; `b:real`] THEN
    ASM_REWRITE_TAC[]]);;

let QCOEFFICIENT_MUL = prove
 (`!h f g a a' b b'.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. b' < Im z ==> ((\n. a' n * nome h z pow n) sums g z) (from 0))
        ==> !n. qcoefficient h (\z. f z * g z) n =
                vsum(0..n)
                  (\i. qcoefficient h f i * qcoefficient h g (n - i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `qcoefficient h f = a /\ qcoefficient h g = a' /\
    qcoefficient h (\z. f z * g z) = \n. vsum(0..n) (\i. a i * a' (n - i))`
   (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_UNIQUE THENL
   [EXISTS_TAC `b:real`; EXISTS_TAC `b':real`; EXISTS_TAC `max b b':real`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`h:real`; `f:complex->complex`; `g:complex->complex`;
    `a:num->complex`; `a':num->complex`; `max b b':real`] QSERIES_MUL) THEN
  ASM_SIMP_TAC[REAL_MAX_LT]);;

let QCOEFFICIENT_NOME_POW_MUL = prove
 (`!h k f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !n. qcoefficient h (\z. nome h z pow k * f z) n =
                if n < k then Cx(&0) else qcoefficient h f (n - k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `qcoefficient h f = a /\
    qcoefficient h (\z. nome h z pow k * f z) =
    \n. if n < k then Cx(&0) else a (n - k)`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC `b:real` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\n. (if n < k then Cx(&0) else a (n - k)) * nome h z pow n) =
    (\n. if n IN from k then a (n - k) * nome h z pow n else vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; IN_FROM; GSYM NOT_LT] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  REWRITE_TAC[FROM_0; SERIES_RESTRICT] THEN
  MP_TAC(ISPECL
   [`k:num`; `\n. (a:num->complex) (n - k) * nome h z pow n`;
    `nome h z pow k * (f:complex->complex) z`; `0`] SUMS_REINDEX) THEN
  REWRITE_TAC[ADD_CLAUSES; ADD_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[COMPLEX_POW_ADD] THEN
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ABS_CONV)
   [COMPLEX_RING `a * q * p = p * a * q`] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[]);;

let QSERIES_TRANSLATION = prove
 (`!h f a b x.
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !z. b < Im z
                ==> ((\n. (a n * nome h (Cx x) pow n) * nome h z pow n) sums
                     f(z + Cx x)) (from 0)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `z + Cx x`) THEN
  ASM_REWRITE_TAC[IM_ADD; IM_CX; REAL_ADD_RID; NOME_ADD; COMPLEX_POW_MUL] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let QCOEFFICIENT_TRANSLATION = prove
 (`!h f a b x.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !n. qcoefficient h (\z. f(z + Cx x)) n =
                qcoefficient h f n * nome h (Cx x) pow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `qcoefficient h f = a /\
    qcoefficient h (\z. f(z + Cx x)) = \n. a n * nome h (Cx x) pow n`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC `b:real` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC QSERIES_TRANSLATION THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A pole of finite order at +i oo: if q^N f(z) is bounded at +i oo, where   *)
(* q = nome h z, then it has an expansion, and so f has one with             *)
(* denominator q^N.                                                          *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_PERIODIC_QSERIES_POLE = prove
 (`!h f b N.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z) /\
        (?B. eventually (\z. norm(nome h z pow N * f z) <= B)
                        at_im_posinfinity)
        ==> !z. b < Im z
                ==> ((\n. qcoefficient h (\z. nome h z pow N * f z) n *
                          nome h z pow n) sums
                     nome h z pow N * f z) (from 0) /\
                    ((\n. qcoefficient h (\z. nome h z pow N * f z) n *
                          nome h z pow n / nome h z pow N) sums
                     f z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`h:real`; `\z. nome h z pow N * (f:complex->complex) z`; `b:real`]
   HOLOMORPHIC_PERIODIC_QCOEFFICIENT) THEN
  ASM_SIMP_TAC[NOME_ADD_PERIOD; REAL_LT_IMP_NZ] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      REWRITE_TAC[HOLOMORPHIC_ON_NOME; ETA_AX];
      EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[th] THEN
    MP_TAC(SPEC `nome h z pow N` (MATCH_MP SERIES_COMPLEX_DIV th))) THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(COMPLEX_FIELD `~(x = Cx(&0)) ==> (x * y) * inv x = y`) THEN
  REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ]);;

(* ------------------------------------------------------------------------- *)
(* Cauchy's inequality and Cauchy's integral formula for the coefficients.   *)
(* ------------------------------------------------------------------------- *)

let QSERIES_COEFFICIENT_BOUND = prove
 (`!h f a b B y n.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        b < y /\ (!z. Im z = y ==> norm(f z) <= B)
        ==> norm(a n) <= B * exp(&2 * pi * &n * y / h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `a:num->complex`; `b:real`]
    QSERIES_POWER_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o SPEC `n:num` o
    check (is_eq o snd o strip_forall o concl)) THEN
  MP_TAC(ISPECL
   [`g:complex->complex`; `Cx(&0)`; `exp(--(&2 * pi * y / h))`; `B:real`;
    `n:num`] CAUCHY_INEQUALITY) THEN
  REWRITE_TAC[REAL_EXP_POS_LT; COMPLEX_SUB_LZERO; NORM_NEG] THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN
     `cball(Cx(&0),exp(--(&2 * pi * y / h))) SUBSET
      ball(Cx(&0),exp(--(&2 * pi * b / h)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET_BALLS; DIST_REFL; REAL_ADD_LID; REAL_EXP_MONO_LT;
                  REAL_LT_NEG2] THEN
      DISJ1_TAC THEN
      ASM_SIMP_TAC[REAL_LT_LMUL_EQ; REAL_LT_DIV2_EQ; PI_POS; REAL_OF_NUM_LT;
                   ARITH];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET];
      ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; BALL_SUBSET_CBALL; SUBSET_TRANS];
      X_GEN_TAC `q:complex` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`h:real`; `q:complex`; `y:real`] NOME_SURJ) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:complex`
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
      SUBGOAL_THEN `(g:complex->complex)(nome h z) = f z` SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  SIMP_TAC[REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; FACT_LT] THEN
  SUBGOAL_THEN
   `exp(--(&2 * pi * y / h)) pow n = inv(exp(&2 * pi * &n * y / h))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_N; GSYM REAL_EXP_NEG] THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[real_div; REAL_INV_INV] THEN REAL_ARITH_TAC]);;

let QCOEFFICIENT_BOUND = prove
 (`!h f b B y n.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z) /\
        (?C. eventually (\z. norm(f z) <= C) at_im_posinfinity) /\
        b < y /\ (!z. Im z = y ==> norm(f z) <= B)
        ==> norm(qcoefficient h f n) <= B * exp(&2 * pi * &n * y / h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QSERIES_COEFFICIENT_BOUND THEN
  MAP_EVERY EXISTS_TAC [`f:complex->complex`; `b:real`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HOLOMORPHIC_PERIODIC_QCOEFFICIENT THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[]);;

let QSERIES_COEFFICIENT_PATH_INTEGRAL = prove
 (`!h f a b w n.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        b < Im w
        ==> ((\z. f z / nome h z pow n) has_path_integral Cx h * a n)
            (linepath(w,w + Cx h))`,
  let lemma = prove
   (`!h f a b y n.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        b < y
        ==> ((\z. f z / nome h z pow n) has_path_integral Cx h * a n)
            (linepath(ii * Cx y,ii * Cx y + Cx h))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`h:real`; `f:complex->complex`; `a:num->complex`; `b:real`]
     QSERIES_POWER_SERIES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o SPEC `n:num` o
      check (is_eq o snd o strip_forall o concl)) THEN
    MP_TAC(ISPECL
     [`g:complex->complex`; `Cx(&0)`; `exp(--(&2 * pi * y / h))`; `n:num`;
      `Cx(&0)`] CAUCHY_HAS_PATH_INTEGRAL_HIGHER_DERIVATIVE_CIRCLEPATH) THEN
    REWRITE_TAC[CENTRE_IN_BALL; REAL_EXP_POS_LT; COMPLEX_SUB_RZERO] THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
       `cball(Cx(&0),exp(--(&2 * pi * y / h))) SUBSET
        ball(Cx(&0),exp(--(&2 * pi * b / h)))`
      ASSUME_TAC THENL
       [REWRITE_TAC[SUBSET_BALLS; DIST_REFL; REAL_ADD_LID; REAL_EXP_MONO_LT;
                    REAL_LT_NEG2] THEN
        DISJ1_TAC THEN
        ASM_SIMP_TAC[REAL_LT_LMUL_EQ; REAL_LT_DIV2_EQ; PI_POS;
                     REAL_OF_NUM_LT; ARITH];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
        ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET];
        ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; BALL_SUBSET_CBALL;
                      SUBSET_TRANS]];
      ALL_TAC] THEN
    REWRITE_TAC[HAS_PATH_INTEGRAL; VECTOR_DERIVATIVE_CIRCLEPATH; CIRCLEPATH;
                VECTOR_DERIVATIVE_LINEPATH_AT; COMPLEX_ADD_LID] THEN
    DISCH_THEN(MP_TAC o SPEC `Cx h / (Cx(&2) * Cx pi * ii)` o
      MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [ALL_TAC; MP_TAC CX_2PII_NZ THEN CONV_TAC COMPLEX_FIELD] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^1` THEN
    SUBGOAL_THEN
     `linepath(ii * Cx y,ii * Cx y + Cx h) x = ii * Cx y + Cx(drop x) * Cx h`
    SUBST1_TAC THENL
     [REWRITE_TAC[linepath; COMPLEX_CMUL; CX_SUB] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `nome h (ii * Cx y + Cx(drop x) * Cx h) =
      Cx(exp(--(&2 * pi * y / h))) * cexp(Cx(&2) * Cx pi * ii * Cx(drop x))`
    ASSUME_TAC THENL
     [REWRITE_TAC[nome; CX_EXP; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
      REWRITE_TAC[CX_NEG; CX_MUL; CX_DIV] THEN
      UNDISCH_TAC `&0 < h` THEN
      DISCH_THEN(MP_TAC o MATCH_MP REAL_LT_IMP_NZ) THEN
      REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:complex->complex)(ii * Cx y + Cx(drop x) * Cx h) =
      g(nome h (ii * Cx y + Cx(drop x) * Cx h))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IM_ADD; IM_MUL_II; RE_CX; GSYM CX_MUL; IM_CX;
                      REAL_ADD_RID];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `q = Cx(exp(--(&2 * pi * y / h))) *
          cexp(Cx(&2) * Cx pi * ii * Cx(drop x))` THEN
    SUBGOAL_THEN `~(q = Cx(&0))` ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN
      REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; REAL_EXP_NZ; CEXP_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(q pow n = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN MP_TAC CX_2PII_NZ THEN
    REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1] THEN
    CONV_TAC COMPLEX_FIELD) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`h:real`; `\z. (f:complex->complex)(z + Cx(Re w))`;
    `\n. (a:num->complex) n * nome h (Cx(Re w)) pow n`;
    `b:real`; `Im w`; `n:num`] lemma) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC QSERIES_TRANSLATION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[HAS_PATH_INTEGRAL_LINEPATH] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(nome h (Cx(Re w)) pow n)` o
    MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
  SUBGOAL_THEN `~(nome h (Cx(Re w)) pow n = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [ALL_TAC; POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^1` THEN
  SUBGOAL_THEN
   `linepath(w,w + Cx h) x =
    linepath(ii * Cx(Im w),ii * Cx(Im w) + Cx h) x + Cx(Re w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[linepath; COMPLEX_CMUL; CX_SUB] THEN
    MP_TAC(SPEC `w:complex` COMPLEX_EXPAND) THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[NOME_ADD; COMPLEX_POW_MUL] THEN
  SUBGOAL_THEN
   `~(nome h (linepath(ii * Cx(Im w),ii * Cx(Im w) + Cx h) x) pow n =
      Cx(&0))`
  MP_TAC THENL [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Limits at +i oo composed with a function whose imaginary part tends to    *)
(* infinity along a net, in particular with the sequence of the multiples of *)
(* a point of the upper half-plane.                                          *)
(* ------------------------------------------------------------------------- *)

let LIM_AT_IM_POSINFINITY_COMPOSE = prove
 (`!net:(A)net f:complex->real^N g l.
        (f --> l) at_im_posinfinity /\
        (!b. eventually (\x. b <= Im(g x)) net)
        ==> ((\x. f(g x)) --> l) net`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LIM_AT_IM_POSINFINITY] THEN
  REWRITE_TAC[tendsto] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e:real` THEN
  ASM_CASES_TAC `&0 < e` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:real`) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  ASM_SIMP_TAC[]);;

let LIM_AT_IM_POSINFINITY_SEQUENTIALLY = prove
 (`!f:complex->real^N l u.
        (f --> l) at_im_posinfinity /\ &0 < Im u
        ==> ((\n. f(Cx(&n) * u)) --> l) sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`sequentially`; `f:complex->real^N`; `\n. Cx(&n) * u`;
                 `l:real^N`] LIM_AT_IM_POSINFINITY_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `b:real` THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY; IM_MUL_CX] THEN
  MP_TAC(SPEC `b / Im u` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN
  TRANS_TAC REAL_LE_TRANS `&N:real` THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE]);;

(* ------------------------------------------------------------------------- *)
(* The cotangent ccos z / csin z tends to -i as Im z tends to +oo, since it  *)
(* is i (q + 1) / (q - 1) with q = cexp(2 i z) = nome pi z. Hence cot(n u)   *)
(* tends to -i for Im u > 0 and to i for Im u < 0.                           *)
(* ------------------------------------------------------------------------- *)

let LIM_CCOT_AT_IM_POSINFINITY = prove
 (`((\z. ccos z / csin z) --> --ii) at_im_posinfinity`,
  SUBGOAL_THEN
   `(\z. ccos z / csin z) =
    (\z. ii * (nome pi z + Cx(&1)) / (nome pi z - Cx(&1)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
    SUBGOAL_THEN `nome pi z = cexp(ii * z) pow 2` SUBST1_TAC THENL
     [REWRITE_TAC[nome; GSYM CEXP_N] THEN AP_TERM_TAC THEN
      MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[ccos; csin; COMPLEX_MUL_LNEG; CEXP_NEG] THEN
    MP_TAC(SPEC `ii * z` CEXP_NZ) THEN
    SPEC_TAC(`cexp(ii * z)`,`e:complex`) THEN GEN_TAC THEN DISCH_TAC THEN
    ASM_CASES_TAC `e pow 2 = Cx(&1)` THENL
     [SUBGOAL_THEN `e - inv e = Cx(&0)` SUBST1_TAC THENL
       [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_FIELD;
        ASM_REWRITE_TAC[COMPLEX_SUB_REFL; complex_div; COMPLEX_INV_0;
                        COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]];
      MP_TAC COMPLEX_POW_II_2 THEN REPEAT(POP_ASSUM MP_TAC) THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `--ii = ii * (Cx(&0) + Cx(&1)) / (Cx(&0) - Cx(&1))`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC LIM_COMPLEX_LMUL THEN MATCH_MP_TAC LIM_COMPLEX_DIV THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC[LIM_CONST; ETA_AX] THEN
    MATCH_MP_TAC LIM_NOME_AT_IM_POSINFINITY THEN REWRITE_TAC[PI_POS];
    MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST; ETA_AX] THEN
    MATCH_MP_TAC LIM_NOME_AT_IM_POSINFINITY THEN REWRITE_TAC[PI_POS];
    CONV_TAC COMPLEX_RING]);;

let LIM_CCOT_IM_POS_SEQUENTIALLY = prove
 (`!u. &0 < Im u
       ==> ((\n. ccos(Cx(&n) * u) / csin(Cx(&n) * u)) --> --ii)
           sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z. ccos z / csin z`; `--ii`; `u:complex`]
    LIM_AT_IM_POSINFINITY_SEQUENTIALLY) THEN
  ASM_REWRITE_TAC[LIM_CCOT_AT_IM_POSINFINITY]);;

let LIM_CCOT_IM_NEG_SEQUENTIALLY = prove
 (`!u. Im u < &0
       ==> ((\n. ccos(Cx(&n) * u) / csin(Cx(&n) * u)) --> ii)
           sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `--u:complex` LIM_CCOT_IM_POS_SEQUENTIALLY) THEN
  ASM_REWRITE_TAC[IM_NEG; REAL_NEG_GT0] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LIM_NEG) THEN
  REWRITE_TAC[COMPLEX_MUL_RNEG; CCOS_NEG; CSIN_NEG; complex_div;
              COMPLEX_INV_NEG; COMPLEX_NEG_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Limits at +i oo are unchanged by a substitution z |-> a z + b with a > 0, *)
(* and finite sums of functions that are eventually bounded along a net are  *)
(* eventually bounded.                                                       *)
(* ------------------------------------------------------------------------- *)

let EVENTUALLY_AT_IM_POSINFINITY_AFFINE = prove
 (`!p a b. &0 < a
           ==> (eventually (\z. p(Cx a * z + b)) at_im_posinfinity <=>
                eventually p at_im_posinfinity)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY] THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_TAC `c:real`) THENL
   [EXISTS_TAC `a * c + Im b` THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(w - b) / Cx a`) THEN
    REWRITE_TAC[IM_DIV_CX; IM_SUB] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `~(Cx a = Cx(&0))` MP_TAC THENL
     [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; CONV_TAC COMPLEX_FIELD];
    EXISTS_TAC `(c - Im b) / a` THEN X_GEN_TAC `z:complex` THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IM_ADD; IM_MUL_CX] THEN ASM_REAL_ARITH_TAC]);;

let LIM_AT_IM_POSINFINITY_AFFINE = prove
 (`!(f:complex->real^N) l a b.
        &0 < a
        ==> (((\z. f(Cx a * z + b)) --> l) at_im_posinfinity <=>
             (f --> l) at_im_posinfinity)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tendsto] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\w. dist((f:complex->real^N) w,l) < e`; `a:real`; `b:complex`]
   EVENTUALLY_AT_IM_POSINFINITY_AFFINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* Division by a power of the nome: a q-series whose coefficients of index   *)
(* less than m vanish can be divided by q^m, and a periodic holomorphic      *)
(* function that tends to 0 at +i oo is still bounded there after division   *)
(* by q.                                                                     *)
(* ------------------------------------------------------------------------- *)

let QSERIES_DIV_NOME_POW = prove
 (`!h f a b m.
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!n. n < m ==> a n = Cx(&0))
        ==> !z. b < Im z
                ==> ((\n. a(n + m) * nome h z pow n) sums
                     f z / nome h z pow m) (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((\n. a n * nome h z pow n) sums (f:complex->complex) z) (from m)`
  MP_TAC THENL
   [ASM_CASES_TAC `m = 0` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\n. (a:num->complex) n * nome h z pow n`;
      `(f:complex->complex) z`; `0`; `m:num`] SUMS_OFFSET) THEN
    ASM_SIMP_TAC[LE_0; LE_1] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[VECTOR_ARITH `x - y:complex = x <=> y = vec 0`] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN
    X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:num->complex) n = Cx(&0)` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
   [ARITH_RULE `m = 0 + m`] THEN
  REWRITE_TAC[GSYM SUMS_REINDEX] THEN
  DISCH_THEN(MP_TAC o SPEC `nome h z pow m` o
    MATCH_MP SERIES_COMPLEX_DIV) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[COMPLEX_POW_ADD] THEN
  SUBGOAL_THEN `~(nome h z pow m = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ]; CONV_TAC COMPLEX_FIELD]);;

let HOLOMORPHIC_PERIODIC_DIV_NOME_BOUNDED = prove
 (`!h f b. &0 < h /\ f holomorphic_on {z | b < Im z} /\
           (!z. b < Im z ==> f(z + Cx h) = f z) /\
           (f --> Cx(&0)) at_im_posinfinity
           ==> ?B. eventually (\z. norm(f z / nome h z) <= B)
                              at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?B. eventually (\z. norm((f:complex->complex) z) <= B) at_im_posinfinity`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LIM_IMP_EVENTUALLY_BOUNDED THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `b:real`]
    HOLOMORPHIC_PERIODIC_QCOEFFICIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `b:real`]
    HOLOMORPHIC_PERIODIC_LIM_NULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`h:real`; `f:complex->complex`; `qcoefficient h (f:complex->complex)`;
    `b:real`; `1`] QSERIES_DIV_NOME_POW) THEN
  ASM_REWRITE_TAC[ARITH_RULE `n < 1 <=> n = 0`; FORALL_UNWIND_THM2;
                  COMPLEX_POW_1] THEN
  DISCH_TAC THEN MATCH_MP_TAC QSERIES_IMP_BOUNDED THEN
  MAP_EVERY EXISTS_TAC
   [`h:real`; `\n. qcoefficient h (f:complex->complex) (n + 1)`; `b:real`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Powers of a q-series without constant term: the expansion of f^m starts   *)
(* with a(1)^m q^m.                                                          *)
(* ------------------------------------------------------------------------- *)

let QSERIES_POW_LOW = prove
 (`!h f a b m.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        a 0 = Cx(&0)
        ==> ?c. (!z. b < Im z
                     ==> ((\n. c n * nome h z pow n) sums f z pow m)
                         (from 0)) /\
                (!n. n < m ==> c n = Cx(&0)) /\
                c m = a 1 pow m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`m:num`,`m:num`) THEN
  INDUCT_TAC THENL
   [EXISTS_TAC `\n. if n = 0 then Cx(&1) else Cx(&0)` THEN
    REWRITE_TAC[complex_pow; QSERIES_CONST; LT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\n. vsum (0..n) (\i. (a:num->complex) i * c(n - i))` THEN
  REWRITE_TAC[complex_pow] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC QSERIES_MUL THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG; COMPLEX_VEC_0] THEN STRIP_TAC THEN
    ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    SUBGOAL_THEN `(c:num->complex)(n - i) = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    TRANS_TAC EQ_TRANS
     `vsum (0..SUC m)
           (\i. if i = 1 then (a:num->complex) 1 * c(m:num) else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[ARITH_RULE `SUC m - 1 = m`]; ALL_TAC] THEN
      ASM_CASES_TAC `i = 0` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0] THEN
      SUBGOAL_THEN `(c:num->complex)(SUC m - i) = Cx(&0)`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[VSUM_DELTA; IN_NUMSEG] THEN
      ASM_REWRITE_TAC[ARITH_RULE `0 <= 1 /\ 1 <= SUC m`; complex_pow]]]);;

let QCOEFFICIENT_POW_LOW = prove
 (`!h f a b m.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        a 0 = Cx(&0)
        ==> (!n. n < m ==> qcoefficient h (\z. f z pow m) n = Cx(&0)) /\
            qcoefficient h (\z. f z pow m) m = a 1 pow m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC o
    SPEC `m:num` o MATCH_MP (ONCE_REWRITE_RULE[SWAP_FORALL_THM]
     (REWRITE_RULE[RIGHT_IMP_FORALL_THM] (GEN_ALL(SPEC_ALL QSERIES_POW_LOW)))))
  THEN
  SUBGOAL_THEN `qcoefficient h (\z. (f:complex->complex) z pow m) = c`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC `b:real` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A function with a q-series differs from its constant term by O(|q|),      *)
(* uniformly on each closed half-plane inside the domain of the expansion.   *)
(* ------------------------------------------------------------------------- *)

let QSERIES_TAIL_BOUND = prove
 (`!h f a b y.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        b < y
        ==> ?C. !z. y <= Im z ==> norm(f z - a 0) <= C * norm(nome h z)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `q0 = nome h (ii * Cx y)` THEN
  SUBGOAL_THEN `norm(q0:complex) = exp(--(&2 * pi * y / h))` ASSUME_TAC THENL
   [EXPAND_TAC "q0" THEN REWRITE_TAC[NORM_NOME; IM_MUL_II; RE_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(q0:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `real_summable (from 1) (\n. norm((a:num->complex) n * q0 pow n))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_SUMMABLE_FROM_ELSEWHERE THEN EXISTS_TAC `0` THEN
    REWRITE_TAC[REAL_SUMMABLE; o_DEF] THEN EXPAND_TAC "q0" THEN
    MATCH_MP_TAC QSERIES_ABSCONV THEN
    MAP_EVERY EXISTS_TAC [`f:complex->complex`; `b:real`] THEN
    ASM_REWRITE_TAC[IM_MUL_II; RE_CX];
    ALL_TAC] THEN
  EXISTS_TAC
   `real_infsum (from 1) (\n. norm((a:num->complex) n * q0 pow n)) /
    norm(q0:complex)` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC SERIES_BOUND THEN
  MAP_EVERY EXISTS_TAC
   [`\n. (a:num->complex) n * nome h z pow n`;
    `\n. norm(nome h z) / norm(q0:complex) *
         norm((a:num->complex) n * q0 pow n)`;
    `from 1`] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`\n. (a:num->complex) n * nome h z pow n`;
                   `(f:complex->complex) z`; `0`; `1`] SUMS_OFFSET) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_RID] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM REAL_SUMS] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
     [REAL_ARITH `s / q0 * q:real = q / q0 * s`] THEN
    MATCH_MP_TAC REAL_SERIES_LMUL THEN ASM_REWRITE_TAC[REAL_SUMS_INFSUM];
    X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `norm(nome h z) <= norm(q0:complex)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[NORM_NOME_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `?m. n = SUC m` (CHOOSE_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `n - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; real_pow] THEN
    SUBGOAL_THEN
     `norm(nome h z) / norm(q0:complex) *
      norm((a:num->complex)(SUC m)) * norm q0 * norm q0 pow m =
      (norm(a(SUC m)) * norm(nome h z)) * norm q0 pow m`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < norm(q0:complex)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    SIMP_TAC[REAL_LE_MUL; NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[NORM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Functions that are sums of q-series with integer coefficients on a        *)
(* half-plane b < Im z: there is a sequence a of integers such that f(z) is  *)
(* the sum of the a(n) q^n, q = nome h z, for all z with b < Im z. Integer   *)
(* constants, sums, differences, integer multiples, products and powers of   *)
(* such functions are of the same kind (in this form the lemmas can be       *)
(* chained by MATCH_MP_TAC). The last two lemmas relate this to              *)
(* qcoefficient: the q-coefficients of such a function are integers (for     *)
(* h > 0), and a function that is the sum of its q-series on the half-plane, *)
(* with integers as q-coefficients, is of this kind. Finally, a finite sum   *)
(* of complex numbers Cx x with integers x is again of this form.            *)
(* ------------------------------------------------------------------------- *)

let INTEGER_QSERIES_CONST = prove
 (`!h b c. integer c
           ==> ?a. (!n. integer(a n)) /\
                   !z. b < Im z
                       ==> ((\n. Cx(a n) * nome h z pow n) sums Cx c)
                           (from 0)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `\n. if n = 0 then c else &0` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[INTEGER_CLOSED];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `Cx c`; `z:complex`] QSERIES_CONST) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[]]);;

let INTEGER_QSERIES_ADD = prove
 (`!h f g b.
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0)) /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums g z) (from 0))
        ==> ?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums f z + g z)
                        (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `a':num->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\n. (a:num->real) n + a' n` THEN
  ASM_SIMP_TAC[INTEGER_ADD; CX_ADD; COMPLEX_ADD_RDISTRIB] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_ADD THEN ASM_SIMP_TAC[]);;

let INTEGER_QSERIES_SUB = prove
 (`!h f g b.
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0)) /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums g z) (from 0))
        ==> ?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums f z - g z)
                        (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `a':num->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\n. (a:num->real) n - a' n` THEN
  ASM_SIMP_TAC[INTEGER_SUB; CX_SUB; COMPLEX_SUB_RDISTRIB] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_SUB THEN ASM_SIMP_TAC[]);;

let INTEGER_QSERIES_CMUL = prove
 (`!h f b c.
        integer c /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0))
        ==> ?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums Cx c * f z)
                        (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\n. c * (a:num->real) n` THEN
  ASM_SIMP_TAC[INTEGER_MUL; CX_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  ASM_SIMP_TAC[]);;

let INTEGER_QSERIES_MUL = prove
 (`!h f g b.
        &0 < h /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0)) /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums g z) (from 0))
        ==> ?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums f z * g z)
                        (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `a':num->real` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `\n. sum(0..n) (\i. (a:num->real) i * a'(n - i))` THEN
  ASM_SIMP_TAC[INTEGER_SUM; INTEGER_MUL] THEN
  MP_TAC(ISPECL
   [`h:real`; `f:complex->complex`; `g:complex->complex`;
    `\n. Cx((a:num->real) n)`; `\n. Cx((a':num->real) n)`; `b:real`]
   QSERIES_MUL) THEN
  ASM_REWRITE_TAC[GSYM CX_MUL; VSUM_CX]);;

let INTEGER_QSERIES_POW = prove
 (`!h f b m.
        &0 < h /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0))
        ==> ?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums f z pow m)
                        (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`m:num`,`m:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[complex_pow] THENL
   [MATCH_MP_TAC INTEGER_QSERIES_CONST THEN REWRITE_TAC[INTEGER_CLOSED];
    MATCH_MP_TAC INTEGER_QSERIES_MUL THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `a:num->real` THEN ASM_REWRITE_TAC[]]);;

let INTEGER_QSERIES_IMP_QCOEFFICIENT = prove
 (`!h f b.
        &0 < h /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0))
        ==> !n. ?x. integer x /\ qcoefficient h f n = Cx x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `qcoefficient h f = \n. Cx((a:num->real) n)` SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC `b:real` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `n:num` THEN EXISTS_TAC `(a:num->real) n` THEN
    ASM_REWRITE_TAC[]]);;

let INTEGER_QCOEFFICIENT_IMP_QSERIES = prove
 (`!h f b.
        (!z. b < Im z
             ==> ((\n. qcoefficient h f n * nome h z pow n) sums f z)
                 (from 0)) /\
        (!n. ?x. integer x /\ qcoefficient h f n = Cx x)
        ==> ?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `\n. Re(qcoefficient h f n)` THEN
  SUBGOAL_THEN
   `!n. integer(Re(qcoefficient h f n)) /\
        Cx(Re(qcoefficient h f n)) = qcoefficient h f n`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  ASM_REWRITE_TAC[RE_CX]);;

(* ------------------------------------------------------------------------- *)
(* Termwise differentiation of a series in the nome: if f(z) is the sum of   *)
(* the a(n) q^n, q = nome h z, on the half-plane b < Im z, then there the    *)
(* derivative of f is 2 pi i / h times the sum of the n a(n) q^n. So         *)
(* f' h / (2 pi i), the derivative q d/dq with respect to the nome, has the  *)
(* coefficients n a(n). (A series in the nome is a power series composed     *)
(* with the nome, so this is POWER_SERIES_AND_DERIVATIVE_0 with the chain    *)
(* rule.)                                                                    *)
(* ------------------------------------------------------------------------- *)

let QSERIES_COMPLEX_DERIVATIVE = prove
 (`!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !z. b < Im z
                ==> ((\n. (Cx(&n) * a n) * nome h z pow n) sums
                     complex_derivative f z * Cx h / (Cx(&2) * Cx pi * ii))
                    (from 0)`,
  let lemma = prove
   (`!h f a b z.
          &0 < h /\
          (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
          b < Im z
          ==> ?d. ((\n. (Cx(&n) * a n) * nome h z pow n) sums d) (from 0) /\
                  (f has_complex_derivative Cx(&2) * Cx pi * ii / Cx h * d)
                  (at z)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `y = (b + Im z) / &2` THEN
    SUBGOAL_THEN `b < y /\ y < Im z` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`from 0`; `a:num->complex`; `exp(--(&2 * pi * y / h))`]
      POWER_SERIES_AND_DERIVATIVE_0) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM NOME_II_CX; summable] THEN
      EXISTS_TAC `(f:complex->complex)(ii * Cx y)` THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IM_MUL_II; RE_CX];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
     (X_CHOOSE_THEN `g':complex->complex`
       (MP_TAC o GEN `w:complex` o SPEC `nome h w`))) THEN
    ASM_SIMP_TAC[NORM_NOME_LT] THEN DISCH_TAC THEN
    EXISTS_TAC `nome h z * (g':complex->complex)(nome h z)` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `nome h z` o MATCH_MP SERIES_COMPLEX_LMUL o
        CONJUNCT1 o CONJUNCT2) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_CASES_TAC `n = 0` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
      FIRST_X_ASSUM(SUBST1_TAC o
        MATCH_MP (ARITH_RULE `~(n = 0) ==> n = SUC(n - 1)`)) THEN
      REWRITE_TAC[SUC_SUB1; complex_pow] THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      MAP_EVERY EXISTS_TAC
       [`(g:complex->complex) o nome h`; `{w | y < Im w}`] THEN
      REWRITE_TAC[REWRITE_RULE[real_gt] OPEN_HALFSPACE_IM_GT] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; o_THM] THEN CONJ_TAC THENL
       [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
        MATCH_MP_TAC SERIES_UNIQUE THEN
        MAP_EVERY EXISTS_TAC [`\n. a n * nome h w pow n`; `from 0`] THEN
        ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN
         `Cx(&2) * Cx pi * ii / Cx h * nome h z * g'(nome h z) =
          g'(nome h z) * (Cx(&2) * Cx pi * ii / Cx h * nome h z)`
        SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
        MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN
        ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_NOME]]]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`h:real`; `f:complex->complex`; `a:num->complex`; `b:real`; `z:complex`]
   lemma) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:complex` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
  SUBGOAL_THEN
   `(Cx(&2) * Cx pi * ii / Cx h * d) * Cx h / (Cx(&2) * Cx pi * ii) = d`
  SUBST1_TAC THENL
   [MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN MP_TAC II_NZ THEN
    SUBGOAL_THEN `~(Cx h = Cx(&0))` MP_TAC THENL
     [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; CONV_TAC COMPLEX_FIELD];
    ASM_REWRITE_TAC[]]);;

let HAS_COMPLEX_DERIVATIVE_QSERIES = prove
 (`!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !z. b < Im z
                ==> (f has_complex_derivative
                     Cx(&2) * Cx pi * ii / Cx h *
                     infsum (from 0) (\n. (Cx(&n) * a n) * nome h z pow n))
                    (at z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:complex` o
    MATCH_MP QSERIES_COMPLEX_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP INFSUM_UNIQUE) THEN
  SUBGOAL_THEN
   `Cx(&2) * Cx pi * ii / Cx h *
    complex_derivative f z * Cx h / (Cx(&2) * Cx pi * ii) =
    complex_derivative f z`
  SUBST1_TAC THENL
   [MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN MP_TAC II_NZ THEN
    SUBGOAL_THEN `~(Cx h = Cx(&0))` MP_TAC THENL
     [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; CONV_TAC COMPLEX_FIELD];
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `{z | b < Im z}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[REWRITE_RULE[real_gt] OPEN_HALFSPACE_IM_GT] THEN
    MATCH_MP_TAC QSERIES_IMP_HOLOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `a:num->complex`] THEN
    ASM_REWRITE_TAC[]]);;

let QCOEFFICIENT_COMPLEX_DERIVATIVE = prove
 (`!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !n. qcoefficient h (complex_derivative f) n =
                Cx(&2) * Cx pi * ii * Cx(&n) / Cx h * qcoefficient h f n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP QCOEFFICIENT_UNIQUE) THEN
  MP_TAC(ISPECL
   [`h:real`; `complex_derivative f`;
    `\n. Cx(&2) * Cx pi * ii * Cx(&n) / Cx h * (a:num->complex) n`;
    `b:real`] QCOEFFICIENT_UNIQUE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:complex` o
    MATCH_MP QSERIES_COMPLEX_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&2) * Cx pi * ii / Cx h` o
    MATCH_MP SERIES_COMPLEX_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
    MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN MP_TAC II_NZ THEN
    SUBGOAL_THEN `~(Cx h = Cx(&0))` MP_TAC THENL
     [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; CONV_TAC COMPLEX_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of a function that is holomorphic on a half-plane b < Im z *)
(* and bounded at +i oo tends to 0 there, by Cauchy's inequality on discs of *)
(* large radius.                                                             *)
(* ------------------------------------------------------------------------- *)

let LIM_COMPLEX_DERIVATIVE_AT_IM_POSINFINITY = prove
 (`!f b. f holomorphic_on {z | b < Im z} /\
         (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
         ==> (complex_derivative f --> Cx(&0)) at_im_posinfinity`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY; LIM_AT_IM_POSINFINITY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `B:real` (X_CHOOSE_TAC `c:real`))) THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `r = &2 * (abs B + &1) / e` THEN
  SUBGOAL_THEN `&0 < r /\ (abs B + &1) / r < e` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(abs B + &1) / (&2 * (abs B + &1) / e) = e / &2`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(REAL_FIELD
       `&0 < x /\ &0 < e ==> x / (&2 * x / e) = e / &2`) THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `max b c + r + &1` THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[dist; COMPLEX_SUB_RZERO] THEN
  SUBGOAL_THEN `!w. w IN cball(z,r) ==> b < Im w /\ c <= Im w`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_CBALL; dist] THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MP_TAC(SPEC `z - w:complex` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[IM_SUB] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `z:complex`; `Cx(&0)`; `r:real`; `abs B + &1`; `1`]
   CAUCHY_HIGHER_COMPLEX_DERIVATIVE_BOUND) THEN
  ASM_REWRITE_TAC[HIGHER_COMPLEX_DERIVATIVE_1; ARITH; REAL_POW_1] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `{z | b < Im z}` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      ASM_MESON_TAC[BALL_SUBSET_CBALL; SUBSET];
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `{z | b < Im z}` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_IN_BALL_0] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= B ==> x < abs B + &1`) THEN
      ASM_MESON_TAC[BALL_SUBSET_CBALL; SUBSET]];
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* If f is the sum of a q-series and f / q^m is bounded at +i oo, the        *)
(* coefficients of index less than m vanish (a converse of                   *)
(* QSERIES_DIV_NOME_POW); and the nome of period n to the power n is the     *)
(* nome of period 1.                                                         *)
(* ------------------------------------------------------------------------- *)

let QSERIES_BOUNDED_DIV_NOME_POW = prove
 (`!h f a b m.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (?B. eventually (\z. norm(f z / nome h z pow m) <= B)
                        at_im_posinfinity)
        ==> !n. n < m ==> a n = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i. i < n ==> (a:num->complex) i = Cx(&0)` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `at_im_posinfinity` LIM_UNIQUE) THEN
  EXISTS_TAC `\z. (f:complex->complex) z / nome h z pow n` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT_IM_POSINFINITY] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`h:real`; `\z. (f:complex->complex) z / nome h z pow n`;
      `\i. (a:num->complex)(i + n)`; `b:real`] QSERIES_LIMIT) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC QSERIES_DIV_NOME_POW THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `(\z. (f:complex->complex) z / nome h z pow n) =
      (\z. f z / nome h z pow m * nome h z pow (m - n))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
      SUBGOAL_THEN `nome h z pow m = nome h z pow (m - n) * nome h z pow n`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `~(nome h z pow n = Cx(&0)) /\
                    ~(nome h z pow (m - n) = Cx(&0))`
      MP_TAC THENL
       [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ]; CONV_TAC COMPLEX_FIELD];
      MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL_EVENTUALLY_BOUNDED THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC LIM_NULL_COMPLEX_POW THEN
      ASM_SIMP_TAC[LIM_NOME_AT_IM_POSINFINITY; ETA_AX] THEN
      ASM_ARITH_TAC]]);;

let NOME_POW_NUM = prove
 (`!n z. ~(n = 0) ==> nome (&n) z pow n = nome (&1) z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NOME_POW; nome] THEN AP_TERM_TAC THEN
  REWRITE_TAC[COMPLEX_DIV_1] THEN
  SUBGOAL_THEN `~(Cx(&n) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The expansion of z |-> f(d z): if f(z) is the sum of the a(n) q^n, then   *)
(* f(d z) is the sum of the a(n / d) q^n over the multiples n of d.          *)
(* (QSERIES_NUM_DILATION and QCOEFFICIENT_NUM_DILATION are the same facts,   *)
(* with the half-plane written as b / &d < Im z and with the coefficients of *)
(* f as qcoefficient h f.)                                                   *)
(* ------------------------------------------------------------------------- *)

let QSERIES_DILATION = prove
 (`!h f a b d.
        ~(d = 0) /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !z. b < &d * Im z
                ==> ((\n. (if d divides n then a(n DIV d) else Cx(&0)) *
                          nome h z pow n)
                     sums f(Cx(&d) * z)) (from 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&d) * z`) THEN
  ASM_REWRITE_TAC[IM_MUL_CX; GSYM NOME_POW; COMPLEX_POW_POW] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV
   [GSYM(MATCH_MP SERIES_DILATION th)]) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM]);;

let QCOEFFICIENT_DILATION = prove
 (`!h f a b d n.
        &0 < h /\ ~(d = 0) /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> qcoefficient h (\z. f(Cx(&d) * z)) n =
            if d divides n then a(n DIV d) else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`h:real`; `\z. (f:complex->complex)(Cx(&d) * z)`;
    `\n. if d divides n then (a:num->complex)(n DIV d) else Cx(&0)`;
    `max b (&0)`] QCOEFFICIENT_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_MAX_LT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`h:real`; `f:complex->complex`; `a:num->complex`; `b:real`; `d:num`]
   QSERIES_DILATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  TRANS_TAC REAL_LTE_TRANS `Im z` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC);;

let QSERIES_NUM_DILATION = prove
 (`!h f a b d.
        ~(d = 0) /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !z. b / &d < Im z
                ==> ((\n. (if d divides n then a(n DIV d) else Cx(&0)) *
                          nome h z pow n) sums
                     f(Cx(&d) * z)) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`h:real`; `f:complex->complex`; `a:num->complex`; `b:real`; `d:num`]
   QSERIES_DILATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  ASM_SIMP_TAC[GSYM REAL_LT_LDIV_EQ; REAL_OF_NUM_LT; LT_NZ]);;

let QCOEFFICIENT_NUM_DILATION = prove
 (`!h f a b d.
        &0 < h /\ ~(d = 0) /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !n. qcoefficient h (\z. f(Cx(&d) * z)) n =
                if d divides n then qcoefficient h f (n DIV d) else Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `a:num->complex`; `b:real`]
    QCOEFFICIENT_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC QCOEFFICIENT_DILATION THEN EXISTS_TAC `b:real` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The function z |-> cnj(f(--cnj z)): it is bounded or has a limit at       *)
(* +i oo if f does, and if f is the sum of a series in the nome then it is   *)
(* the sum of the series with the conjugate coefficients.                    *)
(* ------------------------------------------------------------------------- *)

let EVENTUALLY_BOUNDED_CNJ_AT_IM_POSINFINITY = prove
 (`!f. (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
       ==> ?B. eventually (\z. norm(cnj(f(--cnj z))) <= B)
                          at_im_posinfinity`,
  GEN_TAC THEN REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY; COMPLEX_NORM_CNJ] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IM_NEG; IM_CNJ; REAL_NEG_NEG]);;

let LIM_CNJ_AT_IM_POSINFINITY = prove
 (`!f l. (f --> l) at_im_posinfinity
         ==> ((\z. cnj(f(--cnj z))) --> cnj l) at_im_posinfinity`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LIM_AT_IM_POSINFINITY; dist; GSYM CNJ_SUB;
              COMPLEX_NORM_CNJ] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e:real` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IM_NEG; IM_CNJ; REAL_NEG_NEG]);;

let QSERIES_CNJ = prove
 (`!h f a b.
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !z. b < Im z
                ==> ((\n. cnj(a n) * nome h z pow n) sums cnj(f(--cnj z)))
                    (from 0)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `--cnj z`) THEN
  ASM_REWRITE_TAC[IM_NEG; IM_CNJ; REAL_NEG_NEG] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM SUMS_CNJ] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; CNJ_MUL; CNJ_POW] THEN X_GEN_TAC `n:num` THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[nome; CNJ_CEXP; CNJ_DIV; CNJ_MUL; CNJ_CX; CNJ_II; CNJ_NEG;
              CNJ_CNJ] THEN
  AP_TERM_TAC THEN REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let QCOEFFICIENT_CNJ = prove
 (`!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !n. qcoefficient h (\z. cnj(f(--cnj z))) n =
                cnj(qcoefficient h f n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `a:num->complex`; `b:real`]
    QCOEFFICIENT_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`h:real`; `\z. cnj((f:complex->complex)(--cnj z))`;
    `\n. cnj((a:num->complex) n)`; `b:real`] QCOEFFICIENT_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC QSERIES_CNJ THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* On the imaginary axis a series in the nome is an exponential series in t: *)
(* f(i t) - a(0) is the sum of the a(m) exp(-2 pi m t / h), m >= 1.          *)
(* ------------------------------------------------------------------------- *)

let QSERIES_II_CX_SUMS = prove
 (`!h f a b t.
        (!z. b < Im z ==> ((\m. a m * nome h z pow m) sums f z) (from 0)) /\
        b < t
        ==> ((\m. a m * cexp(--Cx(&2 * pi * &m * t / h))) sums
             (f(ii * Cx t) - a 0)) (from 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ii * Cx t`) THEN
  ASM_REWRITE_TAC[IM_MUL_II; RE_CX] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\m. (a:num->complex) m * nome h (ii * Cx t) pow m`;
    `(f:complex->complex)(ii * Cx t)`; `0`; `1`] SUMS_OFFSET) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_RID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN AP_TERM_TAC THEN
  REWRITE_TAC[NOME_II_CX; GSYM CX_POW; GSYM REAL_EXP_N; GSYM CX_NEG;
              GSYM CX_EXP] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN
  REAL_ARITH_TAC);;
