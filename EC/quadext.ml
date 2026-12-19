(* ========================================================================= *)
(* Quadratic extensions of rings, as used to define x25519 and x448.         *)
(* ========================================================================= *)

needs "EC/misc.ml";;

(* ------------------------------------------------------------------------- *)
(* The quadratic extension r[sqrt(a)] of a ring r, for a numeral a. This is  *)
(* used in "EC/x25519.ml" and "EC/x448.ml" to get a field over which every   *)
(* element of the prime field is a square (as in Bernstein's original paper  *)
(* https://cr.yp.to/ecdh/curve25519-20060209.pdf). It could be further       *)
(* subsumed by a general algebraic extension construction.                   *)
(* ------------------------------------------------------------------------- *)

let quadratic_extension = new_definition
 `quadratic_extension (r:A ring) a =
        ring((ring_carrier r CROSS ring_carrier r),
             (ring_0 r,ring_0 r),
             (ring_1 r,ring_0 r),
             (\(x,y). ring_neg r x,ring_neg r y),
             (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
             (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                           (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))`;;

let QUADRATIC_EXTENSION = prove
 (`(!(r:A ring) a. ring_carrier(quadratic_extension r a) =
                   ring_carrier r CROSS ring_carrier r) /\
   (!(r:A ring) a. ring_0 (quadratic_extension r a) =
                   (ring_0 r,ring_0 r)) /\
   (!(r:A ring) a. ring_1 (quadratic_extension r a) =
                   (ring_1 r,ring_0 r)) /\
   (!(r:A ring) a. ring_neg (quadratic_extension r a) =
                   \(x,y). ring_neg r x,ring_neg r y) /\
   (!(r:A ring) a. ring_add (quadratic_extension r a) =
                   \(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) /\
   (!(r:A ring) a. ring_mul (quadratic_extension r a) =
                   \(x1,y1) (x2,y2).
                     ring_add r (ring_mul r x1 x2)
                                (ring_mul r (ring_of_num r a)
                                            (ring_mul r y1 y2)),
                     ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))`,
  REWRITE_TAC[AND_FORALL_THM] THEN REPEAT GEN_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl quadratic_extension)))))
   (CONJUNCT2 ring_tybij)))) THEN
  REWRITE_TAC[GSYM quadratic_extension] THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN TRY RING_CARRIER_TAC THEN RING_TAC;
    DISCH_TAC THEN
    ASM_REWRITE_TAC[ring_carrier; ring_0; ring_1; ring_neg;
                    ring_add; ring_mul]]);;

let RING_HOMOMORPHISM_INTO_QUADRATIC_EXTENSION = prove
 (`!(r:A ring) a.
    ring_homomorphism (r,quadratic_extension r a) (\x. (x,ring_0 r))`,
  REWRITE_TAC[RING_HOMOMORPHISM; QUADRATIC_EXTENSION; PAIR_EQ] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
  REPEAT STRIP_TAC THEN TRY RING_CARRIER_TAC THEN RING_TAC);;

let RING_MONOMORPHISM_INTO_QUADRATIC_EXTENSION = prove
 (`!(r:A ring) a.
    ring_monomorphism (r,quadratic_extension r a) (\x. (x,ring_0 r))`,
  REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTO_QUADRATIC_EXTENSION] THEN
  SIMP_TAC[QUADRATIC_EXTENSION; PAIR_EQ]);;

let RING_OF_NUM_QUADRATIC_EXTENSION = prove
 (`!(r:A ring) a n.
        ring_of_num (quadratic_extension r a) n = (ring_of_num r n,ring_0 r)`,
  GEN_TAC THEN GEN_TAC THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[ring_of_num; QUADRATIC_EXTENSION] THEN
  REWRITE_TAC[PAIR_EQ] THEN RING_TAC);;

let RING_OF_INT_QUADRATIC_EXTENSION = prove
 (`!(r:A ring) a n.
        ring_of_int (quadratic_extension r a) n = (ring_of_int r n,ring_0 r)`,
  REWRITE_TAC[FORALL_INT_CASES; RING_OF_INT_NEG; RING_OF_INT_OF_NUM] THEN
  REWRITE_TAC[RING_OF_NUM_QUADRATIC_EXTENSION; QUADRATIC_EXTENSION] THEN
  REWRITE_TAC[RING_NEG_0]);;

let RING_CHAR_QUADRATIC_EXTENSION = prove
 (`!(r:A ring) a. ring_char (quadratic_extension r a) = ring_char r`,
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
  MESON_TAC[RING_MONOMORPHISM_INTO_QUADRATIC_EXTENSION]);;

let FIELD_QUADRATIC_EXTENSION = prove
 (`!(r:A ring) a.
        field r /\
        (!d. d IN ring_carrier r ==> ~(ring_pow r d 2 = ring_of_num r a))
        ==> field(quadratic_extension r a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[field; QUADRATIC_EXTENSION] THEN
  REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  ABBREV_TAC `d:A = ring_sub r (ring_pow r x 2)
                               (ring_mul r (ring_of_num r a)
                                           (ring_pow r y 2))` THEN
  SUBGOAL_THEN `~(d:A = ring_0 r)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_div r x y:A`) THEN
    ASM_SIMP_TAC[RING_DIV] THEN
    POP_ASSUM(SUBST_ALL_TAC o SYM) THEN FIELD_TAC;
    MAP_EVERY EXISTS_TAC
     [`ring_div r x d:A`; `ring_div r (ring_neg r y) d:A`] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
    FIRST_X_ASSUM(K ALL_TAC o SPEC `x:A`) THEN FIELD_TAC]);;
