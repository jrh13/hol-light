(* ========================================================================= *)
(* curve448, in its plain Montgomery form.                                   *)
(* ========================================================================= *)

needs "EC/montgomery.ml";;
needs "EC/excluderoots.ml";;
needs "EC/computegroup.ml";;

add_curve montgomery_curve;;
add_curveneg montgomery_neg;;
add_curveadd montgomery_add;;

(* ------------------------------------------------------------------------- *)
(* Characterizing low-order points on a Montgomery curve.                    *)
(* ------------------------------------------------------------------------- *)

let MONTGOMERY_GROUP_ELEMENT_ORDER_EQ_2 = prove
 (`!f (a:A) b p.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_nonsingular(f,a,b) /\
        p IN group_carrier(montgomery_group(f,a,b))
        ==> (group_element_order (montgomery_group(f,a,b)) p = 2 <=>
             ?x. p = SOME(x,ring_0 f))`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_2_ALT] THEN
  ASM_SIMP_TAC[MONTGOMERY_GROUP; FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[montgomery_neg; option_DISTINCT; option_INJ; PAIR_EQ; IN] THEN
  REWRITE_TAC[montgomery_curve; UNWIND_THM1] THEN
  UNDISCH_TAC `~(ring_char(f:A ring) = 2)` THEN
  ASM_SIMP_TAC[GSYM RING_CHAR_DIVIDES_PRIME; PRIME_2] THEN FIELD_TAC);;

let MONTGOMERY_GROUP_ELEMENT_ORDER_EQ_4 = prove
 (`!f (a:A) b p.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_strongly_nonsingular(f,a,b) /\
        p IN group_carrier(montgomery_group(f,a,b))
        ==> (group_element_order (montgomery_group(f,a,b)) p = 4 <=>
             ?y. p = SOME(ring_1 f,y) \/ p = SOME(ring_neg f (ring_1 f),y))`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `montgomery_nonsingular(f,a:A,b)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MONTGOMERY_STRONGLY_NONSINGULAR_IMP_NONSINGULAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`]
    MONTGOMERY_STRONGLY_NONSINGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ARITH_RULE `4 = 2 * 2`] THEN
  ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_MUL; DIVIDES_REFL; ARITH_EQ] THEN
  X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MONTGOMERY_GROUP_ELEMENT_ORDER_EQ_2; GROUP_POW] THEN
  SUBGOAL_THEN
   `!q. q IN group_carrier(montgomery_group(f,a:A,b))
        ==> ((?x. q = SOME(x,ring_0 f)) <=> q = SOME(ring_0 f,ring_0 f))`
   (fun th -> ASM_SIMP_TAC[th; GROUP_POW]) THENL
   [ASM_SIMP_TAC[MONTGOMERY_GROUP] THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; IN] THEN
    REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ; UNWIND_THM1] THEN
    ASM_MESON_TAC[];
    ASM_SIMP_TAC[GROUP_POW_2]] THEN
  UNDISCH_TAC `p IN group_carrier(montgomery_group(f,a:A,b))` THEN
  ASM_SIMP_TAC[MONTGOMERY_GROUP] THEN
  SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[montgomery_add; option_DISTINCT; option_INJ; PAIR_EQ; IN] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`]) THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[montgomery_curve] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[EXISTS_OR_THM; RIGHT_EXISTS_AND_THM;
              MESON[] `!a:A. ?x. a = x`] THEN
  UNDISCH_TAC `~(ring_char(f:A ring) = 2)` THEN
  ASM_SIMP_TAC[GSYM RING_CHAR_DIVIDES_PRIME; PRIME_2] THEN
  REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ]
  THENL
   [SUBGOAL_THEN `~(y:A = ring_0 f)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (is_iff o concl)) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      REWRITE_RULE[montgomery_strongly_nonsingular]) THEN
    FIELD_TAC;
    REWRITE_TAC[DE_MORGAN_THM] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL; RING_NEG_EQ_0; RING_1]]);;

let MONTGOMERY_GROUP_ELEMENT_ORDER_EQ_8 = prove
 (`!f (a:A) b p.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        montgomery_strongly_nonsingular(f,a,b) /\
        p IN group_carrier(montgomery_group(f,a,b)) /\
        group_element_order (montgomery_group(f,a,b)) p = 8
        ==> (?z. z IN ring_carrier f /\
                 ring_pow f z 2 = ring_add f a (ring_of_num f 2)) \/
            (?z. z IN ring_carrier f /\
                 ring_pow f z 2 = ring_sub f (ring_of_num f 2) a)`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `montgomery_nonsingular(f,a:A,b)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MONTGOMERY_STRONGLY_NONSINGULAR_IMP_NONSINGULAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`]
    MONTGOMERY_STRONGLY_NONSINGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
  REWRITE_TAC[ARITH_RULE `8 = 2 * 4`] THEN
  ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_MUL; ARITH_EQ;
               DIVIDES_CONV `2 divides 4`] THEN
  ASM_SIMP_TAC[MONTGOMERY_GROUP_ELEMENT_ORDER_EQ_4; GROUP_POW] THEN
  ASM_SIMP_TAC[GROUP_POW_2] THEN
  UNDISCH_TAC `p IN group_carrier(montgomery_group(f,a:A,b))` THEN
  ASM_SIMP_TAC[MONTGOMERY_GROUP] THEN
  SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[montgomery_add; option_DISTINCT; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[SET_RULE
   `(x:(A#A)option) IN montgomery_curve(C:A ring#A#A) <=>
    montgomery_curve C x`] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_CASES_TAC `x:A = ring_0 f` THEN
  ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  UNDISCH_TAC `montgomery_curve(f,a:A,b) (SOME(x,y))` THEN
  REWRITE_TAC[montgomery_curve; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  UNDISCH_TAC `~(ring_char(f:A ring) = 2)` THEN
  ASM_SIMP_TAC[GSYM RING_CHAR_DIVIDES_PRIME; PRIME_2] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(y:A = ring_0 f)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_iff o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[montgomery_strongly_nonsingular]) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` (DISJ_CASES_THEN
   (MP_TAC o CONJUNCT1))) THEN
  DISCH_TAC THENL [DISJ1_TAC; DISJ2_TAC] THENL
   [EXISTS_TAC `ring_div f (ring_pow f (ring_sub f x (ring_1 f)) 2)
                           (ring_mul f (ring_of_num f 2) x):A`;
    EXISTS_TAC `ring_div f (ring_pow f (ring_add f x (ring_1 f)) 2)
                           (ring_mul f (ring_of_num f 2) x):A`] THEN
  CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
  FIELD_TAC THEN NOT_RING_CHAR_DIVIDES_TAC);;

(* ------------------------------------------------------------------------- *)
(* Parameters for curve448 from https://www.rfc-editor.org/rfc/rfc7748.      *)
(* Here n_448 is the large prime factor of the group order, the full group   *)
(* order being 4 * n_448. Likewise C_448 is the standard base point with     *)
(* u = 5 (and the v coordinate given in the RFC) generating the prime order  *)
(* subgroup and CC_448 is a generator for the full group. The definitions    *)
(* of p_448 and n_448 are exactly those in "EC/edwards448.ml".               *)
(* ------------------------------------------------------------------------- *)

let p_448 = define `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;
let n_448 = define `n_448 = 181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779`;;
let A_448 = define `A_448 = 156326`;;
let B_448 = define `B_448 = 1`;;
let C_448 = define `C_448 = SOME(&5:int,&355293926785568175264127502063783334808976399387714271831880898435169088786967410002932673765864550910142774147268105838985595290606362:int)`;;
let CC_448 = define `CC_448 = SOME(&684191908085971894818195669496986912204076068717931502327893378622798752089953291359083089762919263043343103906699085954152451622643488:int,&198179391851900589919736161647526446420255408337590325478341264544753359635375894273755702825949266481284738529541330044148597099042269:int)`;;

let curve448 = define
 `curve448 = (integer_mod_ring p_448,&A_448:int,&1:int)`;;

(* ------------------------------------------------------------------------- *)
(* Primality of the field characteristic and (sub)group order.               *)
(* ------------------------------------------------------------------------- *)

let P_448 = prove
 (`p_448 = 2 EXP 448 - 2 EXP 224 - 1`,
  REWRITE_TAC[p_448] THEN ARITH_TAC);;

let N_448 = prove
 (`n_448 = 2 EXP 446 - 0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d`,
  REWRITE_TAC[n_448] THEN ARITH_TAC);;

let PRIME_P448 = prove
 (`prime p_448`,
  REWRITE_TAC[p_448] THEN (CONV_TAC o PRIME_RULE)
 ["2"; "3"; "5"; "7"; "11"; "13"; "17"; "19"; "23"; "29"; "31"; "37"; "41";
   "43"; "59"; "61"; "67"; "109"; "137"; "149"; "151"; "197"; "223"; "229";
   "271"; "443"; "463"; "593"; "613"; "641"; "727"; "1481"; "1549"; "1979";
   "2437"; "2531"; "2683"; "2963"; "6197"; "9749"; "17449"; "18287"; "47497";
   "116989"; "189989"; "196687"; "217003"; "379979"; "411743"; "1466449";
   "1609403"; "2916841"; "6700417"; "36753053"; "1255525949"; "1335912079";
   "1764234391"; "3402277943"; "32061889897"; "25136521679249";
   "97859369123353"; "34741861125639557"; "36131535570665139281";
   "1469495262398780123809"; "167773885276849215533569";
   "596242599987116128415063"; "37414057161322375957408148834323969"]);;

let PRIME_N448 = prove
 (`prime n_448`,
  REWRITE_TAC[n_448] THEN (CONV_TAC o PRIME_RULE)
 ["2"; "3"; "5"; "7"; "11"; "13"; "17"; "19"; "23"; "31"; "41"; "43"; "53";
   "61"; "67"; "71"; "79"; "83"; "89"; "97"; "101"; "113"; "137"; "167";
   "173"; "179"; "193"; "197"; "311"; "337"; "347"; "373"; "431"; "691";
   "821"; "991"; "1609"; "1933"; "2239"; "3217"; "3449"; "4051"; "6577";
   "14221"; "16657"; "34483"; "41389"; "51473"; "64817"; "74551"; "142211";
   "227393"; "766223"; "816763"; "894613"; "3009341"; "3578453"; "4847597";
   "7156907"; "9801157"; "15643211"; "35796097"; "47840521"; "671065561";
   "765448337"; "8464734851"; "342682509629"; "95024118539459";
   "760192948315673"; "2746144996771313789";
   "163131120638915058577002756917"; "929098197455246849020086750707";
   "6730519843040614479184435237013"; "3591893631361984318311655378233263";
   "392279121964710096549298451519713063";
   "547972593843380542316719287015009101629889568888367769396279985548530313239"]);;

(* ------------------------------------------------------------------------- *)
(* Strong nonsingularity, and the fact that A + 2 and 2 - A are nonsquares,  *)
(* which together pin down the points of order 2, 4 and 8.                   *)
(* ------------------------------------------------------------------------- *)

let MONTGOMERY_STRONGLY_NONSINGULAR_CURVE448 = prove
 (`montgomery_strongly_nonsingular curve448`,
  REWRITE_TAC[montgomery_strongly_nonsingular; curve448] THEN
  REWRITE_TAC[A_448; p_448] THEN
  CONV_TAC(DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN
  REWRITE_TAC[INTEGER_MOD_RING_ROOT_EXISTS] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[EULER_CRITERION; REWRITE_RULE[p_448] PRIME_P448] THEN
  CONV_TAC(DEPTH_CONV
   (NUM_SUB_CONV ORELSEC NUM_DIV_CONV ORELSEC DIVIDES_CONV)) THEN
  REWRITE_TAC[CONG] THEN CONV_TAC(ONCE_DEPTH_CONV EXP_MOD_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let MONTGOMERY_NONSINGULAR_CURVE448 = prove
 (`montgomery_nonsingular curve448`,
  REWRITE_TAC[montgomery_nonsingular; curve448; p_448] THEN
  REWRITE_TAC[A_448; p_448; IN_INTEGER_MOD_RING_CARRIER] THEN
  CONV_TAC(DEPTH_CONV
   (INTEGER_MOD_RING_RED_CONV ORELSEC INT_RED_CONV)));;

let NONSQUARE_CURVE448_APLUS2 = prove
 (`~(?z. z IN ring_carrier(integer_mod_ring p_448) /\
         ring_pow (integer_mod_ring p_448) z 2 =
         ring_add (integer_mod_ring p_448) (&A_448)
                  (ring_of_num (integer_mod_ring p_448) 2))`,
  REWRITE_TAC[A_448; p_448] THEN
  CONV_TAC(DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN
  REWRITE_TAC[INTEGER_MOD_RING_ROOT_EXISTS] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[EULER_CRITERION; REWRITE_RULE[p_448] PRIME_P448] THEN
  CONV_TAC(DEPTH_CONV
   (NUM_SUB_CONV ORELSEC NUM_DIV_CONV ORELSEC DIVIDES_CONV)) THEN
  REWRITE_TAC[CONG] THEN CONV_TAC(ONCE_DEPTH_CONV EXP_MOD_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let NONSQUARE_CURVE448_2MINUSA = prove
 (`~(?z. z IN ring_carrier(integer_mod_ring p_448) /\
         ring_pow (integer_mod_ring p_448) z 2 =
         ring_sub (integer_mod_ring p_448)
                  (ring_of_num (integer_mod_ring p_448) 2) (&A_448))`,
  REWRITE_TAC[A_448; p_448] THEN
  CONV_TAC(DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN
  REWRITE_TAC[INTEGER_MOD_RING_ROOT_EXISTS] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[EULER_CRITERION; REWRITE_RULE[p_448] PRIME_P448] THEN
  CONV_TAC(DEPTH_CONV
   (NUM_SUB_CONV ORELSEC NUM_DIV_CONV ORELSEC DIVIDES_CONV)) THEN
  REWRITE_TAC[CONG] THEN CONV_TAC(ONCE_DEPTH_CONV EXP_MOD_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Definition of the curve group and proof of its key properties.            *)
(* ------------------------------------------------------------------------- *)

let curve448_group = define
 `curve448_group =
    montgomery_group(integer_mod_ring p_448,&A_448,&1)`;;

let CURVE448_GROUP = prove
 (`group_carrier curve448_group =
     montgomery_curve(integer_mod_ring p_448,&A_448,&1) /\
   group_id curve448_group =
     NONE /\
   group_inv curve448_group =
     montgomery_neg(integer_mod_ring p_448,&A_448,&1) /\
   group_mul curve448_group =
     montgomery_add(integer_mod_ring p_448,&A_448,&1)`,
  REWRITE_TAC[curve448_group] THEN MATCH_MP_TAC MONTGOMERY_GROUP THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR; PRIME_P448] THEN
  REWRITE_TAC[A_448; B_448; p_448; montgomery_nonsingular] THEN
  SIMP_TAC[INTEGER_MOD_RING_CLAUSES; ARITH; IN_ELIM_THM] THEN
  CONV_TAC INT_REDUCE_CONV);;

add_ecgroup [A_448; B_448; p_448] CURVE448_GROUP;;

let FINITE_GROUP_CARRIER_CURVE448 = prove
 (`FINITE(group_carrier curve448_group)`,
  REWRITE_TAC[CURVE448_GROUP] THEN MATCH_MP_TAC FINITE_MONTGOMERY_CURVE THEN
  REWRITE_TAC[FINITE_INTEGER_MOD_RING;
              FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
  REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV);;

let GENERATOR_IN_GROUP_CARRIER_CURVE448 = prove
 (`C_448 IN group_carrier curve448_group`,
  REWRITE_TAC[C_448] THEN CONV_TAC ECGROUP_CARRIER_CONV);;

let GROUP_ELEMENT_ORDER_CURVE448_C448 = prove
 (`group_element_order curve448_group C_448 = n_448`,
  SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME;
           GENERATOR_IN_GROUP_CARRIER_CURVE448; PRIME_N448] THEN
  REWRITE_TAC[C_448; el 1 (CONJUNCTS CURVE448_GROUP);
              option_DISTINCT] THEN
  REWRITE_TAC[n_448] THEN CONV_TAC(LAND_CONV ECGROUP_POW_CONV) THEN
  REFL_TAC);;

let FULLGENERATOR_IN_GROUP_CARRIER_CURVE448 = prove
 (`CC_448 IN group_carrier curve448_group`,
  REWRITE_TAC[CC_448] THEN CONV_TAC ECGROUP_CARRIER_CONV);;

let GROUP_ELEMENT_ORDER_CURVE448_CC448 = prove
 (`group_element_order curve448_group CC_448 = 4 * n_448`,
  ABBREV_TAC
   `h = SOME
     (&726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365438,
      &528950257000142451010969798134146496096806208096258258133290419984524923934728256972792120570883515182233459997657945594599653183173011)
    :(int#int)option` THEN
  SUBGOAL_THEN
   `h IN group_carrier curve448_group /\
    group_element_order curve448_group h = 4`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [CONV_TAC ECGROUP_CARRIER_CONV;
      SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_ALT; ARITH]] THEN
    DISCH_TAC THEN REWRITE_TAC[CURVE448_GROUP] THEN CONJ_TAC THENL
     [CONV_TAC(LAND_CONV ECGROUP_POW_CONV) THEN REFL_TAC; ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ_ALT] THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
    CONV_TAC(RAND_CONV(LAND_CONV ECGROUP_POW_CONV)) THEN
    REWRITE_TAC[option_DISTINCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `CC_448 = group_mul curve448_group h C_448` SUBST1_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[C_448; CC_448] THEN
    CONV_TAC(RAND_CONV ECGROUP_MUL_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_ELEMENT_ORDER_MUL_EQ o
    lhand o snd) THEN
  ASM_REWRITE_TAC[GROUP_ELEMENT_ORDER_CURVE448_C448] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_CURVE448] THEN CONJ_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[C_448] THEN
    CONV_TAC(BINOP_CONV ECGROUP_MUL_CONV) THEN REFL_TAC;
    REWRITE_TAC[n_448] THEN CONV_TAC COPRIME_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The points of order 1, 2, 4 and 8 and the group order.                    *)
(* ------------------------------------------------------------------------- *)

let CURVE448_ORDER_1 = prove
 (`{p | p IN group_carrier curve448_group /\
        group_element_order curve448_group p = 1} = {NONE}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `p:(int#int)option` THEN
  MATCH_MP_TAC(MESON[]
   `!a'. a' IN G /\ (x IN G ==> (P x <=> x = a')) /\ a' = a
         ==> (x IN G /\ P x <=> x = a)`) THEN
  EXISTS_TAC `group_id curve448_group` THEN
  REWRITE_TAC[GROUP_ELEMENT_ORDER_EQ_1; GROUP_ID] THEN
  REWRITE_TAC[CURVE448_GROUP]);;

let CURVE448_ORDER_2 = prove
 (`{p | p IN group_carrier curve448_group /\
        group_element_order curve448_group p = 2} = {SOME(&0,&0)}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `p:(int#int)option` THEN
  MATCH_MP_TAC(MESON[]
   `a IN G /\ (x IN G ==> (P x <=> x = a))
    ==> (x IN G /\ P x <=> x = a)`) THEN
  CONJ_TAC THENL [CONV_TAC ECGROUP_CARRIER_CONV; DISCH_TAC] THEN
  REWRITE_TAC[curve448_group] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MONTGOMERY_GROUP_ELEMENT_ORDER_EQ_2 o
    lhand o snd) THEN
  REWRITE_TAC[GSYM curve448_group] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM curve448; MONTGOMERY_NONSINGULAR_CURVE448] THEN
    REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
    REWRITE_TAC[INTEGER_MOD_RING_CHAR; IN_INTEGER_MOD_RING_CARRIER] THEN
    REWRITE_TAC[A_448; p_448; GSYM INT_OF_NUM_EQ] THEN
    CONV_TAC INT_REDUCE_CONV;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INTEGER_MOD_RING_CLAUSES]] THEN
  MP_TAC(ISPECL [`integer_mod_ring p_448`; `&A_448:int`; `&1:int`]
    MONTGOMERY_STRONGLY_NONSINGULAR) THEN
  REWRITE_TAC[REWRITE_RULE[curve448]
    MONTGOMERY_STRONGLY_NONSINGULAR_CURVE448] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
    REWRITE_TAC[INTEGER_MOD_RING_CHAR; IN_INTEGER_MOD_RING_CARRIER] THEN
    REWRITE_TAC[A_448; p_448; GSYM INT_OF_NUM_EQ] THEN
    CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN DISCH_TAC] THEN
  UNDISCH_TAC `p IN group_carrier curve448_group` THEN
  REWRITE_TAC[CURVE448_GROUP] THEN
  SPEC_TAC(`p:(int#int)option`,`p:(int#int)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ;
              UNWIND_THM1; UNWIND_THM2] THEN
  REWRITE_TAC[SET_RULE
   `(x:(int#int)option) IN montgomery_curve(C:int ring#int#int) <=>
    montgomery_curve C x`] THEN
  ASM_MESON_TAC[]);;

let CURVE448_ORDER_4 = prove
 (`{p | p IN group_carrier curve448_group /\
        group_element_order curve448_group p = 4} =
   {SOME(&p_448 - &1,&528950257000142451010969798134146496096806208096258258133290419984524923934728256972792120570883515182233459997657945594599653183173011),
    SOME(&p_448 - &1,&197888467295464439538354009753858038256835152591059802148199779196087404232002515713604263127793030747855424464185691766453844835192428)}`,
  let lemma = prove
   (`!f a s x y:A.
          field f /\ a IN ring_carrier f /\ s IN ring_carrier f /\
          x IN ring_carrier f /\ y IN ring_carrier f /\
          ~(?z. z IN ring_carrier f /\
                ring_pow f z 2 = ring_add f a (ring_of_num f 2)) /\
          ring_pow f s 2 = ring_sub f a (ring_of_num f 2) /\
          ring_mul f (ring_1 f) (ring_pow f y 2) =
          ring_add f (ring_pow f x 3)
                     (ring_add f (ring_mul f a (ring_pow f x 2)) x)
          ==> (x = ring_1 f \/ x = ring_neg f (ring_1 f) <=>
               x = ring_neg f (ring_1 f) /\ (y = s \/ y = ring_neg f s))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[NOT_EXISTS_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[] THEN
    FIELD_TAC)
  and ring1 = prove
   (`ring_1(integer_mod_ring p_448) = &1`,
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; p_448] THEN
    CONV_TAC INT_REDUCE_CONV) in
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `p:(int#int)option` THEN
  MATCH_MP_TAC(MESON[]
   `(a IN G /\ b IN G) /\ (x IN G ==> (P x <=> x = a \/ x = b))
    ==> (x IN G /\ P x <=> x = a \/ x = b)`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[p_448] THEN CONV_TAC INT_REDUCE_CONV THEN
    CONJ_TAC THEN CONV_TAC ECGROUP_CARRIER_CONV;
    DISCH_TAC] THEN
  REWRITE_TAC[curve448_group] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MONTGOMERY_GROUP_ELEMENT_ORDER_EQ_4 o
    lhand o snd) THEN
  REWRITE_TAC[GSYM curve448_group] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REWRITE_RULE[curve448]
      MONTGOMERY_STRONGLY_NONSINGULAR_CURVE448] THEN
    REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
    REWRITE_TAC[INTEGER_MOD_RING_CHAR; IN_INTEGER_MOD_RING_CARRIER] THEN
    REWRITE_TAC[A_448; p_448; GSYM INT_OF_NUM_EQ] THEN
    CONV_TAC INT_REDUCE_CONV;
    DISCH_THEN SUBST1_TAC] THEN
  UNDISCH_TAC `p IN group_carrier curve448_group` THEN
  REWRITE_TAC[CURVE448_GROUP] THEN
  SPEC_TAC(`p:(int#int)option`,`p:(int#int)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[SET_RULE
   `(x:(int#int)option) IN montgomery_curve(C:int ring#int#int) <=>
    montgomery_curve C x`] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN
  REWRITE_TAC[montgomery_curve] THEN STRIP_TAC THEN
  REWRITE_TAC[EXISTS_OR_THM; RIGHT_EXISTS_AND_THM;
              MESON[] `!a:int. ?x. a = x`] THEN
  MP_TAC(REWRITE_RULE[ring1] (ISPECL
   [`integer_mod_ring p_448`; `&A_448:int`;
    `&528950257000142451010969798134146496096806208096258258133290419984524923934728256972792120570883515182233459997657945594599653183173011:int`;
    `x:int`; `y:int`] lemma)) THEN
  ASM_REWRITE_TAC[NONSQUARE_CURVE448_APLUS2; ring1] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P448;
                IN_INTEGER_MOD_RING_CARRIER] THEN
    REWRITE_TAC[A_448; p_448] THEN
    CONV_TAC(DEPTH_CONV(INTEGER_MOD_RING_RED_CONV ORELSEC INT_RED_CONV));
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[p_448] THEN
  CONV_TAC(DEPTH_CONV(INTEGER_MOD_RING_RED_CONV ORELSEC INT_RED_CONV)) THEN
  CONV_TAC TAUT);;

let CURVE448_ORDER_8 = prove
 (`{p | p IN group_carrier curve448_group /\
        group_element_order curve448_group p = 8} = {}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
  X_GEN_TAC `p:(int#int)option` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring p_448`; `&A_448:int`; `&1:int`;
                 `p:(int#int)option`] MONTGOMERY_GROUP_ELEMENT_ORDER_EQ_8) THEN
  ASM_REWRITE_TAC[GSYM curve448_group; GSYM curve448;
                  MONTGOMERY_STRONGLY_NONSINGULAR_CURVE448] THEN
  REWRITE_TAC[NONSQUARE_CURVE448_APLUS2; NONSQUARE_CURVE448_2MINUSA] THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CHAR; IN_INTEGER_MOD_RING_CARRIER] THEN
  REWRITE_TAC[A_448; p_448; GSYM INT_OF_NUM_EQ] THEN
  CONV_TAC INT_REDUCE_CONV);;

let SIZE_CURVE448_GROUP = prove
 (`group_carrier curve448_group HAS_SIZE (4 * n_448)`,
  REWRITE_TAC[HAS_SIZE; FINITE_GROUP_CARRIER_CURVE448] THEN
  MP_TAC(ISPECL [`curve448_group`; `CC_448`]
    GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
  REWRITE_TAC[FINITE_GROUP_CARRIER_CURVE448;
              FULLGENERATOR_IN_GROUP_CARRIER_CURVE448] THEN
  REWRITE_TAC[divides; LEFT_IMP_EXISTS_THM;
              GROUP_ELEMENT_ORDER_CURVE448_CC448] THEN
  X_GEN_TAC `d:num` THEN
  ASM_CASES_TAC `d = 0` THEN
  ASM_SIMP_TAC[CARD_EQ_0; MULT_CLAUSES; GROUP_CARRIER_NONEMPTY;
               FINITE_GROUP_CARRIER_CURVE448] THEN
  ASM_CASES_TAC `d = 1` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
  ASM_CASES_TAC `d = 2` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC(ARITH_RULE
      `~(s = 8 * n) ==> s = (4 * n) * 2 ==> u:num = v`) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`curve448_group`; `2`; `3`] SYLOW_THEOREM) THEN
    ASM_REWRITE_TAC[FINITE_GROUP_CARRIER_CURVE448; PRIME_2; NOT_IMP] THEN
    REWRITE_TAC[n_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(LAND_CONV DIVIDES_CONV) THEN REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:(int#int)option->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `CARD(h:(int#int)option->bool) <= 4` MP_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[] THEN ARITH_TAC] THEN
    TRANS_TAC LE_TRANS
     `CARD{NONE:(int#int)option, SOME(&0:int,&0:int),
           SOME(&p_448 - &1,&528950257000142451010969798134146496096806208096258258133290419984524923934728256972792120570883515182233459997657945594599653183173011),
           SOME(&p_448 - &1,&197888467295464439538354009753858038256835152591059802148199779196087404232002515713604263127793030747855424464185691766453844835192428)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
      SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN ARITH_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `p:(int#int)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated curve448_group h`; `p:(int#int)option`]
      GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
    ASM_SIMP_TAC[FINITE_SUBGROUP_GENERATED; FINITE_GROUP_CARRIER_CURVE448;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED] THEN
    SIMP_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 3`); DIVIDES_PRIMEPOW; PRIME_2] THEN
    REWRITE_TAC[ARITH_RULE `i <= 3 <=> i < 4`; LEFT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[IMP_CONJ] THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC(SET_RULE
     `x IN group_carrier G /\
      {y | y IN group_carrier G /\ group_element_order G y = n} SUBSET s
      ==> group_element_order G x = n ==> x IN s`) THEN
    REWRITE_TAC[CURVE448_ORDER_1; CURVE448_ORDER_2;
                CURVE448_ORDER_4; CURVE448_ORDER_8] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM SET_TAC[];
    MATCH_MP_TAC(ARITH_RULE
     `n * 3 <= n * d /\ s < 3 * n ==> s = n * d ==> u:num = v`) THEN
    REWRITE_TAC[n_448] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM n_448; CURVE448_GROUP] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_BOUND_MONTGOMERY_CURVE o
      lhand o snd) THEN
    REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
    SIMP_TAC[FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING;
             IN_INTEGER_MOD_RING_CARRIER; n_448; p_448;
             INTEGER_MOD_RING; A_448; INT_OF_NUM_CLAUSES; ARITH_EQ] THEN
    ARITH_TAC]);;

let GENERATED_CURVE448_GROUP = prove
 (`subgroup_generated curve448_group {CC_448} = curve448_group`,
  SIMP_TAC[SUBGROUP_GENERATED_ELEMENT_ORDER;
           FULLGENERATOR_IN_GROUP_CARRIER_CURVE448;
           FINITE_GROUP_CARRIER_CURVE448] THEN
  REWRITE_TAC[GROUP_ELEMENT_ORDER_CURVE448_CC448;
              REWRITE_RULE[HAS_SIZE] SIZE_CURVE448_GROUP]);;

let CYCLIC_CURVE448_GROUP = prove
 (`cyclic_group curve448_group`,
  MESON_TAC[CYCLIC_GROUP_ALT; GENERATED_CURVE448_GROUP]);;

let ABELIAN_CURVE448_GROUP = prove
 (`abelian_group curve448_group`,
  MESON_TAC[CYCLIC_CURVE448_GROUP; CYCLIC_IMP_ABELIAN_GROUP]);;
