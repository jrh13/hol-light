(* ========================================================================= *)
(* A 4-isogeny from Edwards curves with a = 1 to Montgomery curves.          *)
(* ========================================================================= *)

needs "EC/edwards.ml";;
needs "EC/montgomery.ml";;
needs "EC/xzprojective.ml";;

(* ------------------------------------------------------------------------- *)
(* The map from Edwards(1,d) to Montgomery(2 - 4 * d,1) defined by           *)
(*                                                                           *)
(*      (x,y) |-> (y^2 / x^2, (2 - x^2 - y^2) * y / x^3)                     *)
(*                                                                           *)
(* sending the points (0,1) and (0,-1) with x = 0 to the point at infinity.  *)
(* This generalizes the 4-isogeny from edwards448 to curve448 in RFC 7748.   *)
(* When d is a nonsquare it is a group homomorphism whose kernel consists of *)
(* (0,1) and (0,-1), the other two points of the kernel over an extension    *)
(* field being points at infinity of the Edwards curve. In general it is not *)
(* the composite of doubling with the Edwards-to-Montgomery birational map   *)
(* of EC/edmont.ml, whose Montgomery curve has A = 2 * (1 + d) / (1 - d):    *)
(* the two values of A agree only for d = 2 (a nonsquare modulo 5, for       *)
(* example), and for edwards448 the two Montgomery curves even have          *)
(* different j-invariants.                                                   *)
(* ------------------------------------------------------------------------- *)

let edwards_montgomery_isogeny = define
 `edwards_montgomery_isogeny (f:A ring) (x,y) =
        if x = ring_0 f then NONE
        else SOME(ring_div f (ring_pow f y 2) (ring_pow f x 2),
                  ring_div f
                   (ring_mul f (ring_sub f (ring_of_num f 2)
                                  (ring_add f (ring_pow f x 2)
                                              (ring_pow f y 2))) y)
                   (ring_pow f x 3))`;;

(* ------------------------------------------------------------------------- *)
(* Basic properties: mapping into the curve, the u coordinate, negation.     *)
(* ------------------------------------------------------------------------- *)

let EDWARDS_MONTGOMERY_ISOGENY_POINT = prove
 (`!f x y:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f
        ==> montgomery_point f (edwards_montgomery_isogeny f (x,y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[edwards_montgomery_isogeny] THEN
  COND_CASES_TAC THEN REWRITE_TAC[montgomery_point] THEN
  CONJ_TAC THEN RING_CARRIER_TAC);;

let EDWARDS_MONTGOMERY_ISOGENY = prove
 (`!f (d:A) p.
        field f /\ d IN ring_carrier f /\ edwards_curve(f,ring_1 f,d) p
        ==> montgomery_curve
             (f,ring_sub f (ring_of_num f 2) (ring_mul f (ring_of_num f 4) d),
              ring_1 f)
             (edwards_montgomery_isogeny f p)`,
  REWRITE_TAC[FORALL_PAIR_THM; edwards_curve; edwards_montgomery_isogeny] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[montgomery_curve] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN FIELD_TAC);;

let EDWARDS_MONTGOMERY_ISOGENY_XMAP = prove
 (`!f x y:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f
        ==> montgomery_xmap f (edwards_montgomery_isogeny f (x,y)) =
            ring_div f (ring_pow f y 2) (ring_pow f x 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[edwards_montgomery_isogeny] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[montgomery_xmap] THEN FIELD_TAC);;

let EDWARDS_MONTGOMERY_ISOGENY_EQ_NONE = prove
 (`!f x y:A.
        edwards_montgomery_isogeny f (x,y) = NONE <=> x = ring_0 f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards_montgomery_isogeny] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT]);;

let EDWARDS_MONTGOMERY_ISOGENY_NEG = prove
 (`!f (a:A) b d p.
        field f /\ d IN ring_carrier f /\ edwards_curve(f,ring_1 f,d) p
        ==> edwards_montgomery_isogeny f (edwards_neg(f,ring_1 f,d) p) =
            montgomery_neg (f,a,b) (edwards_montgomery_isogeny f p)`,
  REWRITE_TAC[FORALL_PAIR_THM; edwards_curve; edwards_neg] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[edwards_montgomery_isogeny] THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[montgomery_neg; option_INJ; PAIR_EQ] THEN
  CONJ_TAC THEN FIELD_TAC);;

let EDWARDS_MONTGOMERY_ISOGENY_NEG2 = prove
 (`!f x y:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f
        ==> edwards_montgomery_isogeny f (ring_neg f x,ring_neg f y) =
            edwards_montgomery_isogeny f (x,y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[edwards_montgomery_isogeny] THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  CONJ_TAC THEN FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* The key fact that the map respects addition. The generic case where the   *)
(* two images have distinct u coordinates, and the doubling case, are both   *)
(* reduced to polynomial identities modulo the curve equations, after the    *)
(* rational functions are brought into a canonical form by a conditional     *)
(* rewriting tactic proving ring carrier and nonzeroness side conditions.    *)
(* The remaining cases are those involving the kernel {(0,1),(0,-1)}, those  *)
(* where the two images are negatives of each other, and that where the      *)
(* second point is the first translated by the kernel element (0,-1).        *)
(* ------------------------------------------------------------------------- *)

let EDWARDS_MONTGOMERY_ISOGENY_ADD =
  let ring_sideprove =
    let mul_th = prove
     (`!f x y:A. field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
                 ~(x = ring_0 f) /\ ~(y = ring_0 f)
                 ==> ~(ring_mul f x y = ring_0 f)`,
      SIMP_TAC[FIELD_MUL_EQ_0])
    and pow_th = prove
     (`!f (x:A) n. field f /\ x IN ring_carrier f /\ ~(x = ring_0 f)
                   ==> ~(ring_pow f x n = ring_0 f)`,
      SIMP_TAC[FIELD_POW_EQ_0]) in
    let siders = map (PART_MATCH rand) [mul_th; pow_th] in
    fun asm ->
      let rec sideprove t =
        try find (fun a -> concl a = t) asm with Failure _ ->
        try RING_CARRIER_RULE asm t with Failure _ ->
        tryfind (fun sfn ->
                   let th = sfn t in
                   let scs = conjuncts(fst(dest_imp(concl th))) in
                   MP th (end_itlist CONJ (map sideprove scs)))
                siders in
      sideprove in
  let SIDE_TAC (asl,w) = ACCEPT_TAC (ring_sideprove (map snd asl) w) (asl,w)
  and COND_REWRITE_TAC lemmas (asl,w) =
    let sideprove = ring_sideprove (map snd asl) in
    let simpers = map (PART_MATCH (lhand o rand)) lemmas in
    let conv tm =
      tryfind (fun sfn ->
                 let th = sfn tm in
                 let scs = conjuncts(fst(dest_imp(concl th))) in
                 MP th (end_itlist CONJ (map sideprove scs)))
              simpers in
    CONV_TAC (TOP_DEPTH_CONV conv) (asl,w) in
  let slope_lemma = prove
   (`!f x1 x2 b1 b2 c1 c2:A.
          field f /\
          x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
          b1 IN ring_carrier f /\ b2 IN ring_carrier f /\
          c1 IN ring_carrier f /\ c2 IN ring_carrier f /\
          ~(x1 = ring_0 f) /\ ~(x2 = ring_0 f) /\
          ~(ring_mul f (ring_pow f x1 2) b2 = ring_mul f (ring_pow f x2 2) b1)
          ==> ring_div f
               (ring_sub f (ring_div f c2 (ring_pow f x2 3))
                           (ring_div f c1 (ring_pow f x1 3)))
               (ring_sub f (ring_div f b2 (ring_pow f x2 2))
                           (ring_div f b1 (ring_pow f x1 2))) =
              ring_div f
               (ring_sub f (ring_mul f c2 (ring_pow f x1 3))
                           (ring_mul f c1 (ring_pow f x2 3)))
               (ring_mul f x1 (ring_mul f x2
                 (ring_sub f (ring_mul f (ring_pow f x1 2) b2)
                             (ring_mul f (ring_pow f x2 2) b1))))`,
    FIELD_TAC)
  and xsum_lemma = prove
   (`!f nl dl a x1 x2 b1 b2:A.
          field f /\
          nl IN ring_carrier f /\ dl IN ring_carrier f /\
          a IN ring_carrier f /\
          x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
          b1 IN ring_carrier f /\ b2 IN ring_carrier f /\
          ~(dl = ring_0 f) /\ ~(x1 = ring_0 f) /\ ~(x2 = ring_0 f)
          ==> ring_sub f
               (ring_sub f
                 (ring_mul f (ring_1 f) (ring_pow f (ring_div f nl dl) 2)) a)
               (ring_add f (ring_div f b1 (ring_pow f x1 2))
                           (ring_div f b2 (ring_pow f x2 2))) =
              ring_div f
               (ring_sub f
                 (ring_sub f
                   (ring_sub f
                     (ring_mul f (ring_pow f x1 2)
                       (ring_mul f (ring_pow f x2 2) (ring_pow f nl 2)))
                     (ring_mul f a
                       (ring_mul f (ring_pow f x1 2)
                         (ring_mul f (ring_pow f x2 2) (ring_pow f dl 2)))))
                   (ring_mul f b1
                     (ring_mul f (ring_pow f x2 2) (ring_pow f dl 2))))
                 (ring_mul f b2
                   (ring_mul f (ring_pow f x1 2) (ring_pow f dl 2))))
               (ring_mul f (ring_pow f x1 2)
                 (ring_mul f (ring_pow f x2 2) (ring_pow f dl 2)))`,
    FIELD_TAC)
  and dslope_lemma = prove
   (`!f a x1 b1 c1:A.
          field f /\ ~(ring_char f divides 2) /\
          a IN ring_carrier f /\ x1 IN ring_carrier f /\
          b1 IN ring_carrier f /\ c1 IN ring_carrier f /\
          ~(x1 = ring_0 f) /\ ~(c1 = ring_0 f)
          ==> ring_div f
               (ring_add f
                 (ring_mul f (ring_of_num f 3)
                    (ring_pow f (ring_div f b1 (ring_pow f x1 2)) 2))
                 (ring_add f
                    (ring_mul f (ring_of_num f 2)
                       (ring_mul f a (ring_div f b1 (ring_pow f x1 2))))
                    (ring_of_num f 1)))
               (ring_mul f (ring_of_num f 2)
                  (ring_mul f (ring_1 f) (ring_div f c1 (ring_pow f x1 3)))) =
              ring_div f
               (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f b1 2))
                 (ring_add f
                    (ring_mul f (ring_of_num f 2)
                       (ring_mul f a (ring_mul f b1 (ring_pow f x1 2))))
                    (ring_pow f x1 4)))
               (ring_mul f (ring_of_num f 2) (ring_mul f c1 x1))`,
    FIELD_TAC)
  and dxsum_lemma = prove
   (`!f nl dl a x1 b1:A.
          field f /\
          nl IN ring_carrier f /\ dl IN ring_carrier f /\
          a IN ring_carrier f /\ x1 IN ring_carrier f /\
          b1 IN ring_carrier f /\
          ~(dl = ring_0 f) /\ ~(x1 = ring_0 f)
          ==> ring_sub f
               (ring_sub f
                 (ring_mul f (ring_1 f) (ring_pow f (ring_div f nl dl) 2)) a)
               (ring_mul f (ring_of_num f 2)
                  (ring_div f b1 (ring_pow f x1 2))) =
              ring_div f
               (ring_sub f
                 (ring_sub f
                   (ring_mul f (ring_pow f nl 2) (ring_pow f x1 2))
                   (ring_mul f a (ring_mul f (ring_pow f dl 2)
                                             (ring_pow f x1 2))))
                 (ring_mul f (ring_of_num f 2)
                    (ring_mul f b1 (ring_pow f dl 2))))
               (ring_mul f (ring_pow f dl 2) (ring_pow f x1 2))`,
    FIELD_TAC)
  and u3_lemma = prove
   (`!f xn yn p m:A.
          field f /\
          xn IN ring_carrier f /\ yn IN ring_carrier f /\
          p IN ring_carrier f /\ m IN ring_carrier f /\
          ~(xn = ring_0 f) /\ ~(p = ring_0 f) /\ ~(m = ring_0 f)
          ==> ring_div f (ring_pow f (ring_div f yn m) 2)
                         (ring_pow f (ring_div f xn p) 2) =
              ring_div f (ring_mul f (ring_pow f yn 2) (ring_pow f p 2))
                         (ring_mul f (ring_pow f xn 2) (ring_pow f m 2))`,
    FIELD_TAC)
  and v3_lemma = prove
   (`!f xn yn p m:A.
          field f /\
          xn IN ring_carrier f /\ yn IN ring_carrier f /\
          p IN ring_carrier f /\ m IN ring_carrier f /\
          ~(xn = ring_0 f) /\ ~(p = ring_0 f) /\ ~(m = ring_0 f)
          ==> ring_div f
               (ring_mul f
                 (ring_sub f (ring_of_num f 2)
                   (ring_add f (ring_pow f (ring_div f xn p) 2)
                               (ring_pow f (ring_div f yn m) 2)))
                 (ring_div f yn m))
               (ring_pow f (ring_div f xn p) 3) =
              ring_div f
               (ring_mul f
                 (ring_sub f (ring_sub f
                    (ring_mul f (ring_of_num f 2)
                      (ring_mul f (ring_pow f p 2) (ring_pow f m 2)))
                    (ring_mul f (ring_pow f xn 2) (ring_pow f m 2)))
                    (ring_mul f (ring_pow f yn 2) (ring_pow f p 2)))
                 (ring_mul f yn p))
               (ring_mul f (ring_mul f xn m)
                  (ring_mul f (ring_pow f xn 2) (ring_pow f m 2)))`,
    FIELD_TAC)
  and vsum_lemma = prove
   (`!f nl dl x1 b1 c1 uu ww:A.
          field f /\
          nl IN ring_carrier f /\ dl IN ring_carrier f /\
          x1 IN ring_carrier f /\ b1 IN ring_carrier f /\
          c1 IN ring_carrier f /\
          uu IN ring_carrier f /\ ww IN ring_carrier f /\
          ~(dl = ring_0 f) /\ ~(x1 = ring_0 f) /\ ~(ww = ring_0 f)
          ==> ring_sub f
               (ring_mul f (ring_div f nl dl)
                 (ring_sub f (ring_div f b1 (ring_pow f x1 2))
                             (ring_div f uu ww)))
               (ring_div f c1 (ring_pow f x1 3)) =
              ring_div f
               (ring_sub f
                 (ring_mul f
                   (ring_mul f nl
                     (ring_sub f (ring_mul f b1 ww)
                                 (ring_mul f (ring_pow f x1 2) uu)))
                   x1)
                 (ring_mul f c1 (ring_mul f dl ww)))
               (ring_mul f (ring_mul f dl (ring_pow f x1 3)) ww)`,
    FIELD_TAC)
  and diveq_lemma = prove
   (`!f a b c e:A.
          field f /\
          a IN ring_carrier f /\ b IN ring_carrier f /\
          c IN ring_carrier f /\ e IN ring_carrier f /\
          ~(b = ring_0 f) /\ ~(e = ring_0 f) /\
          ring_mul f a e = ring_mul f c b
          ==> ring_div f a b = ring_div f c e`,
    FIELD_TAC)
  and diveq_cancel_lemma = prove
   (`!f a b c e k:A.
          field f /\
          a IN ring_carrier f /\ b IN ring_carrier f /\
          c IN ring_carrier f /\ e IN ring_carrier f /\ k IN ring_carrier f /\
          ~(b = ring_0 f) /\ ~(e = ring_0 f) /\ ~(k = ring_0 f) /\
          ring_mul f a e = ring_mul f c b
          ==> ring_div f a (ring_mul f b k) = ring_div f c (ring_mul f e k)`,
    FIELD_TAC)
  and neg_x_lemma = prove
   (`!f (a:A) b x y.
          field f /\ x IN ring_carrier f /\ y IN ring_carrier f
          ==> edwards_montgomery_isogeny f (ring_neg f x,y) =
              montgomery_neg (f,a,b) (edwards_montgomery_isogeny f (x,y))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[edwards_montgomery_isogeny] THEN
    ASM_SIMP_TAC[RING_NEG_EQ_0] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[montgomery_neg; option_INJ; PAIR_EQ] THEN
    CONJ_TAC THEN FIELD_TAC)
  and neg_y_lemma = prove
   (`!f (a:A) b x y.
          field f /\ x IN ring_carrier f /\ y IN ring_carrier f
          ==> edwards_montgomery_isogeny f (x,ring_neg f y) =
              montgomery_neg (f,a,b) (edwards_montgomery_isogeny f (x,y))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[edwards_montgomery_isogeny] THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[montgomery_neg; option_INJ; PAIR_EQ] THEN
    CONJ_TAC THEN FIELD_TAC)
  and add_neg_lemma = prove
   (`!f (a:A) b a' b' p.
          field f /\ ~(ring_char f = 2) /\ montgomery_point f p
          ==> montgomery_add (f,a,b) p (montgomery_neg (f,a',b') p) = NONE`,
    REWRITE_TAC[FIELD_CHAR_NOT2] THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; montgomery_point] THEN
    REWRITE_TAC[montgomery_neg; montgomery_add] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MESON[] `~p ==> (if p then x else y:B) = y`) THEN
    FIELD_TAC)
  and add_neg2_lemma = prove
   (`!f (d:A) x1 y1 x2 y2.
          field f /\ d IN ring_carrier f /\
          x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
          x2 IN ring_carrier f /\ y2 IN ring_carrier f
          ==> edwards_montgomery_isogeny f
                (edwards_add(f,ring_1 f,d) (x1,y1)
                            (ring_neg f x2,ring_neg f y2)) =
              edwards_montgomery_isogeny f
                (edwards_add(f,ring_1 f,d) (x1,y1) (x2,y2))`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[edwards_add; edwards_montgomery_isogeny] THEN
    REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
    TRY CONJ_TAC THEN FIELD_TAC)
  and kernel1_lemma = prove
   (`!f (d:A) y1 x2 y2.
          field f /\ d IN ring_carrier f /\
          y1 IN ring_carrier f /\ x2 IN ring_carrier f /\
          y2 IN ring_carrier f /\ ring_pow f y1 2 = ring_1 f
          ==> edwards_montgomery_isogeny f
                (edwards_add(f,ring_1 f,d) (ring_0 f,y1) (x2,y2)) =
              edwards_montgomery_isogeny f (x2,y2)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[edwards_add; edwards_montgomery_isogeny] THEN
    REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
    TRY CONJ_TAC THEN FIELD_TAC)
  and kernel2_lemma = prove
   (`!f (d:A) x1 y1 y2.
          field f /\ d IN ring_carrier f /\
          x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
          y2 IN ring_carrier f /\ ring_pow f y2 2 = ring_1 f
          ==> edwards_montgomery_isogeny f
                (edwards_add(f,ring_1 f,d) (x1,y1) (ring_0 f,y2)) =
              edwards_montgomery_isogeny f (x1,y1)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[edwards_add; edwards_montgomery_isogeny] THEN
    REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
    TRY CONJ_TAC THEN FIELD_TAC)
  and ueq_lemma = prove
   (`!f d x1 y1 x2 y2:A.
          field f /\ ~(ring_char f = 2) /\ d IN ring_carrier f /\
          x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
          x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
          (!c. c IN ring_carrier f ==> ~(ring_pow f c 2 = d)) /\
          ring_add f (ring_pow f x1 2) (ring_pow f y1 2) =
          ring_add f (ring_1 f)
            (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2))) /\
          ring_add f (ring_pow f x2 2) (ring_pow f y2 2) =
          ring_add f (ring_1 f)
            (ring_mul f d (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2))) /\
          ~(x1 = ring_0 f) /\ ~(x2 = ring_0 f) /\
          ring_mul f (ring_pow f x1 2) (ring_pow f y2 2) =
          ring_mul f (ring_pow f x2 2) (ring_pow f y1 2)
          ==> (x2 = x1 \/ x2 = ring_neg f x1) /\
              (y2 = y1 \/ y2 = ring_neg f y1)`,
    REWRITE_TAC[FIELD_CHAR_NOT2] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_inv f (ring_mul f x2 y1):A`) THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL] THEN FIELD_TAC)
  and zerox_lemma = prove
   (`!f d x1 y1 x2 y2:A.
          field f /\ d IN ring_carrier f /\
          x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
          x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
          ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2) = ring_0 f
          ==> edwards_montgomery_isogeny f
                (edwards_add(f,ring_1 f,d) (x1,y1) (x2,y2)) = NONE`,
    REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[edwards_add; edwards_montgomery_isogeny] THEN
    COND_REWRITE_TAC[FIELD_DIV_EQ_0] THEN REWRITE_TAC[]) in
  let generic_lemma = prove
   (`!f d x1 y1 x2 y2:A.
          field f /\ d IN ring_carrier f /\
          x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
          x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
          ring_add f (ring_pow f x1 2) (ring_pow f y1 2) =
          ring_add f (ring_1 f)
            (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2))) /\
          ring_add f (ring_pow f x2 2) (ring_pow f y2 2) =
          ring_add f (ring_1 f)
            (ring_mul f d (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2))) /\
          ~(x1 = ring_0 f) /\ ~(x2 = ring_0 f) /\
          ~(ring_add f (ring_1 f)
             (ring_mul f d
               (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
            ring_0 f) /\
          ~(ring_sub f (ring_1 f)
             (ring_mul f d
               (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
            ring_0 f) /\
          ~(ring_mul f (ring_pow f x1 2) (ring_pow f y2 2) =
            ring_mul f (ring_pow f x2 2) (ring_pow f y1 2))
          ==> edwards_montgomery_isogeny f
               (edwards_add(f,ring_1 f,d) (x1,y1) (x2,y2)) =
              montgomery_add
               (f,ring_sub f (ring_of_num f 2)
                             (ring_mul f (ring_of_num f 4) d),
                ring_1 f)
               (edwards_montgomery_isogeny f (x1,y1))
               (edwards_montgomery_isogeny f (x2,y2))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[edwards_add; edwards_montgomery_isogeny] THEN
    SUBGOAL_THEN
     `~(ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2):A = ring_0 f) /\
      ~(ring_div f (ring_pow f y1 2) (ring_pow f x1 2):A =
        ring_div f (ring_pow f y2 2) (ring_pow f x2 2))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~(ring_mul f (ring_pow f x1 2) (ring_pow f y2 2):A =
                     ring_mul f (ring_pow f x2 2) (ring_pow f y1 2))` THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      REWRITE_TAC[GSYM DE_MORGAN_THM; CONTRAPOS_THM] THEN FIELD_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_sub f (ring_mul f (ring_pow f x1 2) (ring_pow f y2 2))
                   (ring_mul f (ring_pow f x2 2) (ring_pow f y1 2)):A =
        ring_0 f)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL; RING_POW]; ALL_TAC] THEN
    ASM_REWRITE_TAC[montgomery_add] THEN
    COND_REWRITE_TAC[FIELD_DIV_EQ_0] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [COND_REWRITE_TAC[u3_lemma; slope_lemma] THEN
      COND_REWRITE_TAC[xsum_lemma] THEN
      MATCH_MP_TAC diveq_lemma THEN REPEAT CONJ_TAC THEN
      TRY SIDE_TAC THEN RING_TAC;
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      COND_REWRITE_TAC[u3_lemma; v3_lemma; slope_lemma] THEN
      COND_REWRITE_TAC[vsum_lemma] THEN
      MATCH_MP_TAC diveq_cancel_lemma THEN REPEAT CONJ_TAC THEN
      TRY SIDE_TAC THEN RING_TAC])
  and double_lemma = prove
   (`!f d x1 y1:A.
          field f /\ ~(ring_char f = 2) /\ d IN ring_carrier f /\
          x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
          ring_add f (ring_pow f x1 2) (ring_pow f y1 2) =
          ring_add f (ring_1 f)
            (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2))) /\
          ~(x1 = ring_0 f) /\
          ~(ring_add f (ring_1 f)
             (ring_mul f d
               (ring_mul f x1 (ring_mul f y1 (ring_mul f x1 y1)))) =
            ring_0 f) /\
          ~(ring_sub f (ring_1 f)
             (ring_mul f d
               (ring_mul f x1 (ring_mul f y1 (ring_mul f x1 y1)))) =
            ring_0 f)
          ==> edwards_montgomery_isogeny f
               (edwards_add(f,ring_1 f,d) (x1,y1) (x1,y1)) =
              montgomery_add
               (f,ring_sub f (ring_of_num f 2)
                             (ring_mul f (ring_of_num f 4) d),
                ring_1 f)
               (edwards_montgomery_isogeny f (x1,y1))
               (edwards_montgomery_isogeny f (x1,y1))`,
    REWRITE_TAC[FIELD_CHAR_NOT2] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[edwards_add; edwards_montgomery_isogeny] THEN
    ASM_REWRITE_TAC[montgomery_add] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    SUBGOAL_THEN `~(ring_of_num f 2:A = ring_0 f)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
    ASM_CASES_TAC `y1:A = ring_0 f` THENL
     [ASM_REWRITE_TAC[] THEN COND_REWRITE_TAC[FIELD_DIV_EQ_0] THEN
      COND_REWRITE_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_ADD_LZERO;
                       RING_ADD_RZERO] THEN
      ASM_REWRITE_TAC[] THEN COND_REWRITE_TAC[FIELD_POW_EQ_0] THEN
      ASM_REWRITE_TAC[ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_add f (ring_mul f x1 y1) (ring_mul f y1 x1):A = ring_0 f) /\
      ~(ring_mul f
         (ring_sub f (ring_of_num f 2)
           (ring_add f (ring_1 f)
             (ring_mul f d (ring_mul f (ring_pow f x1 2)
                                       (ring_pow f y1 2)))))
         y1 = ring_0 f)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
        FIELD_TAC;
        UNDISCH_TAC
         `~(ring_sub f (ring_1 f)
            (ring_mul f d
              (ring_mul f x1 (ring_mul f y1 (ring_mul f x1 y1)))) =
            ring_0 (f:A ring))` THEN
        REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
        FIELD_TAC];
      ALL_TAC] THEN
    COND_REWRITE_TAC[FIELD_DIV_EQ_0] THEN ASM_REWRITE_TAC[] THEN
    COND_REWRITE_TAC[FIELD_POW_EQ_0] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [COND_REWRITE_TAC[u3_lemma; dslope_lemma] THEN
      COND_REWRITE_TAC[dxsum_lemma] THEN
      MATCH_MP_TAC diveq_lemma THEN REPEAT CONJ_TAC THEN
      TRY SIDE_TAC THEN RING_TAC;
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      COND_REWRITE_TAC[u3_lemma; v3_lemma; dslope_lemma] THEN
      COND_REWRITE_TAC[vsum_lemma] THEN
      MATCH_MP_TAC diveq_cancel_lemma THEN REPEAT CONJ_TAC THEN
      TRY SIDE_TAC THEN RING_TAC]) in
  prove
   (`!f (d:A) p q.
          field f /\ ~(ring_char f = 2) /\ d IN ring_carrier f /\
          edwards_nonsingular(f,ring_1 f,d) /\ ~(d = ring_0 f) /\
          edwards_curve(f,ring_1 f,d) p /\ edwards_curve(f,ring_1 f,d) q
          ==> edwards_montgomery_isogeny f (edwards_add(f,ring_1 f,d) p q) =
              montgomery_add
               (f,ring_sub f (ring_of_num f 2)
                             (ring_mul f (ring_of_num f 4) d),
                ring_1 f)
               (edwards_montgomery_isogeny f p)
               (edwards_montgomery_isogeny f q)`,
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`f:A ring`; `d:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_1 f:A`; `d:A`; `x1:A`; `y1:A`;
                   `x2:A`; `y2:A`] EDWARDS_NONSINGULAR_DENOMINATORS) THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_1 f:A`; `d:A`; `x1:A`; `y1:A`;
                   `x1:A`; `y1:A`] EDWARDS_NONSINGULAR_DENOMINATORS) THEN
    ASM_REWRITE_TAC[RING_1] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!c:A. c IN ring_carrier f ==> ~(ring_pow f c 2 = d)`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[edwards_nonsingular]) THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[edwards_curve]) THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th)))) THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_POW] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `montgomery_point f (edwards_montgomery_isogeny f (x1:A,y1))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[EDWARDS_MONTGOMERY_ISOGENY_POINT]; ALL_TAC] THEN
    ASM_CASES_TAC `x1:A = ring_0 f` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `ring_pow f y1 2:A = ring_1 f` ASSUME_TAC THENL
       [RING_TAC;
        ASM_SIMP_TAC[kernel1_lemma] THEN
        REWRITE_TAC[edwards_montgomery_isogeny; montgomery_add]];
      ALL_TAC] THEN
    ASM_CASES_TAC `x2:A = ring_0 f` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `ring_pow f y2 2:A = ring_1 f` ASSUME_TAC THENL
       [RING_TAC;
        ASM_SIMP_TAC[kernel2_lemma] THEN
        REWRITE_TAC[edwards_montgomery_isogeny; montgomery_add]];
      ALL_TAC] THEN
    ASM_CASES_TAC
     `ring_mul f (ring_pow f x1 2) (ring_pow f y2 2):A =
      ring_mul f (ring_pow f x2 2) (ring_pow f y1 2)` THENL
     [ALL_TAC; MATCH_MP_TAC generic_lemma THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`f:A ring`; `d:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
      ueq_lemma) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN SUBST_ALL_TAC)
                               (DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
    FIRST
     [MATCH_MP_TAC double_lemma THEN ASM_REWRITE_TAC[] THEN NO_TAC;
      COND_REWRITE_TAC[add_neg2_lemma; EDWARDS_MONTGOMERY_ISOGENY_NEG2] THEN
      MATCH_MP_TAC double_lemma THEN ASM_REWRITE_TAC[] THEN NO_TAC;
      COND_REWRITE_TAC[neg_x_lemma; neg_y_lemma] THEN
      COND_REWRITE_TAC[add_neg_lemma] THEN
      MATCH_MP_TAC zerox_lemma THEN ASM_REWRITE_TAC[] THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Hence the map is a group homomorphism.                                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_EDWARDS_MONTGOMERY_ISOGENY = prove
 (`!f (d:A).
        field f /\ ~(ring_char f = 2) /\ d IN ring_carrier f /\
        edwards_nonsingular(f,ring_1 f,d) /\ ~(d = ring_0 f)
        ==> group_homomorphism
             (edwards_group(f,ring_1 f,d),
              montgomery_group
               (f,ring_sub f (ring_of_num f 2)
                             (ring_mul f (ring_of_num f 4) d),
                ring_1 f))
             (edwards_montgomery_isogeny f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_1 f:A`; `d:A`] EDWARDS_GROUP) THEN
  ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`f:A ring`;
    `ring_sub f (ring_of_num f 2) (ring_mul f (ring_of_num f 4) d):A`;
    `ring_1 f:A`] MONTGOMERY_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_1] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    REWRITE_TAC[montgomery_nonsingular] THEN
    UNDISCH_TAC `edwards_nonsingular(f,ring_1 f,d:A)` THEN
    ASM_REWRITE_TAC[edwards_nonsingular; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 f:A` o CONJUNCT2) THEN
    REWRITE_TAC[RING_1] THEN
    UNDISCH_TAC `~(ring_char(f:A ring) = 2)` THEN
    ASM_SIMP_TAC[GSYM RING_CHAR_DIVIDES_PRIME; PRIME_2] THEN
    REPEAT STRIP_TAC THEN FIELD_TAC THEN NOT_RING_CHAR_DIVIDES_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[SET_RULE
   `x IN edwards_curve(C:A ring#A#A) <=> edwards_curve C x`] THEN
  REWRITE_TAC[SET_RULE
   `(x:(A#A)option) IN montgomery_curve(C:A ring#A#A) <=>
    montgomery_curve C x`] THEN
  ASM_SIMP_TAC[EDWARDS_MONTGOMERY_ISOGENY; EDWARDS_MONTGOMERY_ISOGENY_ADD]);;

let EDWARDS_MONTGOMERY_ISOGENY_POW = prove
 (`!f (d:A) p n.
        field f /\ ~(ring_char f = 2) /\ d IN ring_carrier f /\
        edwards_nonsingular(f,ring_1 f,d) /\ ~(d = ring_0 f) /\
        p IN group_carrier(edwards_group(f,ring_1 f,d))
        ==> edwards_montgomery_isogeny f
             (group_pow (edwards_group(f,ring_1 f,d)) p n) =
            group_pow
             (montgomery_group
               (f,ring_sub f (ring_of_num f 2)
                             (ring_mul f (ring_of_num f 4) d),
                ring_1 f))
             (edwards_montgomery_isogeny f p) n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `d:A`]
    GROUP_HOMOMORPHISM_EDWARDS_MONTGOMERY_ISOGENY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The kernel consists of the identity and the point (0,-1) of order 2.      *)
(* ------------------------------------------------------------------------- *)

let EDWARDS_MONTGOMERY_ISOGENY_KERNEL = prove
 (`!f (d:A) p.
        field f /\ d IN ring_carrier f /\ edwards_curve(f,ring_1 f,d) p
        ==> (edwards_montgomery_isogeny f p = NONE <=>
             p = (ring_0 f,ring_1 f) \/ p = (ring_0 f,ring_neg f (ring_1 f)))`,
  REWRITE_TAC[FORALL_PAIR_THM; EDWARDS_MONTGOMERY_ISOGENY_EQ_NONE] THEN
  REWRITE_TAC[edwards_curve; PAIR_EQ] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `p1:A = ring_0 f` THEN ASM_REWRITE_TAC[] THEN
  FIELD_TAC);;
