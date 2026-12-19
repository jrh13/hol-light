(* ========================================================================= *)
(* edwards448 and curve448 related via the 4-isogeny of RFC 7748.            *)
(* ========================================================================= *)

needs "EC/edmont4.ml";;
needs "EC/edwards448.ml";;
needs "EC/curve448.ml";;
needs "EC/x448.ml";;

(* ------------------------------------------------------------------------- *)
(* The 4-isogeny from edwards448 to curve448 given in RFC 7748, i.e.         *)
(*                                                                           *)
(*      (x,y) |-> (y^2 / x^2, (2 - x^2 - y^2) * y / x^3)                     *)
(*                                                                           *)
(* with the two points (0,1) and (0,-1) of the kernel going to infinity.     *)
(* It maps the RFC 8032 base point F_448 to the standard curve448 base point *)
(* C_448 with u = 5, but the base point E_448 from Hamburg's paper to 2 * C. *)
(* ------------------------------------------------------------------------- *)

let curve448_of_edwards448 = define
 `curve448_of_edwards448 =
        edwards_montgomery_isogeny (integer_mod_ring p_448)`;;

let EDWARDS448_GROUP_ALT = prove
 (`edwards448_group =
   edwards_group(integer_mod_ring p_448,ring_1(integer_mod_ring p_448),
                 &d_448)`,
  REWRITE_TAC[edwards448_group; e_448; p_448] THEN
  CONV_TAC(DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN REWRITE_TAC[]);;

let CURVE448_GROUP_ALT = prove
 (`curve448_group =
   montgomery_group
    (integer_mod_ring p_448,
     ring_sub (integer_mod_ring p_448)
      (ring_of_num (integer_mod_ring p_448) 2)
      (ring_mul (integer_mod_ring p_448)
        (ring_of_num (integer_mod_ring p_448) 4) (&d_448)),
     ring_1 (integer_mod_ring p_448))`,
  REWRITE_TAC[curve448_group; A_448; d_448; p_448] THEN
  CONV_TAC(DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN REWRITE_TAC[]);;

let GROUP_HOMOMORPHISM_EDWARDS448_CURVE448 = prove
 (`group_homomorphism (edwards448_group,curve448_group)
                      curve448_of_edwards448`,
  REWRITE_TAC[EDWARDS448_GROUP_ALT; CURVE448_GROUP_ALT] THEN
  REWRITE_TAC[curve448_of_edwards448] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_EDWARDS_MONTGOMERY_ISOGENY THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P448; INTEGER_MOD_RING_CHAR] THEN
  MP_TAC EDWARDS_NONSINGULAR_448 THEN
  REWRITE_TAC[e_448; d_448; p_448; IN_INTEGER_MOD_RING_CARRIER] THEN
  CONV_TAC(DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN
  CONV_TAC INT_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let CURVE448_OF_EDWARDS448_ADD = prove
 (`!p q. p IN group_carrier edwards448_group /\
         q IN group_carrier edwards448_group
         ==> curve448_of_edwards448 (group_mul edwards448_group p q) =
             group_mul curve448_group
              (curve448_of_edwards448 p) (curve448_of_edwards448 q)`,
  MP_TAC GROUP_HOMOMORPHISM_EDWARDS448_CURVE448 THEN
  SIMP_TAC[GROUP_HOMOMORPHISM]);;

let CURVE448_OF_EDWARDS448_POW = prove
 (`!p n. p IN group_carrier edwards448_group
         ==> curve448_of_edwards448 (group_pow edwards448_group p n) =
             group_pow curve448_group (curve448_of_edwards448 p) n`,
  MP_TAC GROUP_HOMOMORPHISM_EDWARDS448_CURVE448 THEN
  MESON_TAC[GROUP_HOMOMORPHISM_POW]);;

(* ------------------------------------------------------------------------- *)
(* The images of the various base points and generators.                     *)
(* ------------------------------------------------------------------------- *)

let CURVE448_OF_EDWARDS448_F448 = prove
 (`curve448_of_edwards448 F_448 = C_448`,
  REWRITE_TAC[curve448_of_edwards448; edwards_montgomery_isogeny;
              F_448; C_448; p_448] THEN
  CONV_TAC(DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN
  CONV_TAC INT_REDUCE_CONV);;

let CURVE448_OF_EDWARDS448_E448 = prove
 (`curve448_of_edwards448 E_448 = group_pow curve448_group C_448 2`,
  CONV_TAC(RAND_CONV(REWRITE_CONV[C_448] THENC ECGROUP_POW_CONV)) THEN
  REWRITE_TAC[curve448_of_edwards448; edwards_montgomery_isogeny;
              E_448; p_448] THEN
  CONV_TAC(DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN
  CONV_TAC INT_REDUCE_CONV);;

let CURVE448_OF_EDWARDS448_EE448 = prove
 (`curve448_of_edwards448 EE_448 = group_pow curve448_group CC_448 2`,
  CONV_TAC(RAND_CONV(REWRITE_CONV[CC_448] THENC ECGROUP_POW_CONV)) THEN
  REWRITE_TAC[curve448_of_edwards448; edwards_montgomery_isogeny;
              EE_448; p_448] THEN
  CONV_TAC(DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN
  CONV_TAC INT_REDUCE_CONV);;

let CURVE448_OF_EDWARDS448_F448_POW = prove
 (`!n. curve448_of_edwards448 (group_pow edwards448_group F_448 n) =
       group_pow curve448_group C_448 n`,
  SIMP_TAC[CURVE448_OF_EDWARDS448_POW; GENERATOR_IN_GROUP_CARRIER_F448] THEN
  REWRITE_TAC[CURVE448_OF_EDWARDS448_F448]);;

(* ------------------------------------------------------------------------- *)
(* The kernel, and the u coordinate of the image as a function on points.    *)
(* ------------------------------------------------------------------------- *)

let CURVE448_OF_EDWARDS448_EQ_NONE = prove
 (`!p. p IN group_carrier edwards448_group
       ==> (curve448_of_edwards448 p = NONE <=>
            p = (&0,&1) \/ p = (&0,&p_448 - &1))`,
  GEN_TAC THEN REWRITE_TAC[EDWARDS448_GROUP] THEN
  REWRITE_TAC[SET_RULE
   `x IN edwards_curve(C:int ring#int#int) <=> edwards_curve C x`] THEN
  DISCH_TAC THEN REWRITE_TAC[curve448_of_edwards448] THEN
  MP_TAC(ISPECL [`integer_mod_ring p_448`; `&d_448:int`; `p:int#int`]
    EDWARDS_MONTGOMERY_ISOGENY_KERNEL) THEN
  SUBGOAL_THEN `ring_1(integer_mod_ring p_448) = &e_448` SUBST1_TAC THENL
   [REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; e_448; p_448] THEN
    CONV_TAC INT_REDUCE_CONV;
    ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P448]] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; d_448; p_448] THEN
    CONV_TAC INT_REDUCE_CONV;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; e_448; p_448] THEN
  CONV_TAC INT_REDUCE_CONV);;

let MONTGOMERY_XMAP_CURVE448_OF_EDWARDS448 = prove
 (`!x y. (x,y) IN group_carrier edwards448_group
         ==> montgomery_xmap (integer_mod_ring p_448)
                             (curve448_of_edwards448 (x,y)) =
             ring_div (integer_mod_ring p_448)
                      (ring_pow (integer_mod_ring p_448) y 2)
                      (ring_pow (integer_mod_ring p_448) x 2)`,
  REWRITE_TAC[EDWARDS448_GROUP; IN] THEN REWRITE_TAC[edwards_curve] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve448_of_edwards448] THEN
  MATCH_MP_TAC EDWARDS_MONTGOMERY_ISOGENY_XMAP THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P448]);;

(* ------------------------------------------------------------------------- *)
(* Hence the x448 function on the basepoint can be computed via edwards448,  *)
(* e.g. using a fixed-base comb on F_448, as u = y^2 / x^2, which also gives *)
(* the right answer (zero) in the degenerate case x = 0 since the inverse of *)
(* zero is zero in the HOL Light ring theory.                                *)
(* ------------------------------------------------------------------------- *)

let PUREX448_BASE_EDWARDS448 = prove
 (`!n x y.
        group_pow edwards448_group F_448 n = (x,y)
        ==> &(purex448(n,5)) =
            ring_div (integer_mod_ring p_448)
                     (ring_pow (integer_mod_ring p_448) y 2)
                     (ring_pow (integer_mod_ring p_448) x 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring p_448`; `n:num`; `5`; `C_448`]
    PUREX448) THEN
  REWRITE_TAC[CURVE448X_CURVE448_GROUP;
              GENERATOR_IN_GROUP_CARRIER_CURVE448] THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P448; INTEGER_MOD_RING_CHAR] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[montgomery_xmap; C_448; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[p_448] THEN CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[INTEGER_MOD_RING_OF_NUM; INT_OF_NUM_REM]] THEN
  SIMP_TAC[MOD_LT; PUREX448_BOUND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM CURVE448_OF_EDWARDS448_F448_POW] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONTGOMERY_XMAP_CURVE448_OF_EDWARDS448 THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SIMP_TAC[GROUP_POW; GENERATOR_IN_GROUP_CARRIER_F448]);;

let RFCX448_BASE_EDWARDS448 = prove
 (`!n x y.
        group_pow edwards448_group F_448
                  (2 EXP 447 + (n MOD 2 EXP 447 - n MOD 4)) = (x,y)
        ==> &(rfcx448(n,5)) =
            ring_div (integer_mod_ring p_448)
                     (ring_pow (integer_mod_ring p_448) y 2)
                     (ring_pow (integer_mod_ring p_448) x 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP PUREX448_BASE_EDWARDS448) THEN
  REWRITE_TAC[rfcx448] THEN
  SUBGOAL_THEN `5 MOD 2 EXP 448 = 5` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[]]);;
