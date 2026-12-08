(* ========================================================================= *)
(* Calculation with rational-valued reals.                                   *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(* ========================================================================= *)

needs "real.ml";;

(* ------------------------------------------------------------------------- *)
(* Constant for decimal fractions written #xxx.yyy                           *)
(* ------------------------------------------------------------------------- *)

let DECIMAL = new_definition
  `DECIMAL x y = &x / &y`;;

(* ------------------------------------------------------------------------- *)
(* Various handy lemmas.                                                     *)
(* ------------------------------------------------------------------------- *)

let RAT_LEMMA1 = prove
 (`~(y1 = &0) /\ ~(y2 = &0) ==>
      ((x1 / y1) + (x2 / y2) = (x1 * y2 + x2 * y1) * inv(y1) * inv(y2))`,
  STRIP_TAC THEN REWRITE_TAC[real_div; REAL_ADD_RDISTRIB] THEN BINOP_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN AP_TERM_TAC THEN ONCE_REWRITE_TAC
     [AC REAL_MUL_AC `a * b * c = (b * a) * c`];
    REWRITE_TAC[REAL_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN REWRITE_TAC[REAL_EQ_MUL_LCANCEL] THEN
  DISJ2_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_MUL_RINV THEN
  ASM_REWRITE_TAC[]);;

let RAT_LEMMA2 = prove
 (`&0 < y1 /\ &0 < y2 ==>
      ((x1 / y1) + (x2 / y2) = (x1 * y2 + x2 * y1) * inv(y1) * inv(y2))`,
  SMT_TAC[RAT_LEMMA1; REAL_LT_REFL]);;

let RAT_LEMMA3 = prove
 (`&0 < y1 /\ &0 < y2 ==>
      ((x1 / y1) - (x2 / y2) = (x1 * y2 - x2 * y1) * inv(y1) * inv(y2))`,
  DISCH_THEN(MP_TAC o GEN_ALL o MATCH_MP RAT_LEMMA2) THEN
  REWRITE_TAC[real_div] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[real_sub; GSYM REAL_MUL_LNEG]);;

let RAT_LEMMA4 = prove
 (`&0 < y1 /\ &0 < y2 ==> (x1 / y1 <= x2 / y2 <=> x1 * y2 <= x2 * y1)`,
  let lemma = prove
   (`&0 < y ==> (&0 <= x * y <=> &0 <= x)`,
    DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `&0 <= x * (y * inv y)` MP_TAC THENL
       [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV THEN
        MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN `y * inv y = &1` (fun th ->
          REWRITE_TAC[th; REAL_MUL_RID]) THEN
        MATCH_MP_TAC REAL_MUL_RINV THEN
        UNDISCH_TAC `&0 < y` THEN REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC[]]) in
  ONCE_REWRITE_TAC[CONJ_SYM] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[REAL_ARITH `a <= b <=> &0 <= b - a`] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RAT_LEMMA3 th]) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `&0 <= (x2 * y1 - x1 * y2) * inv y2` THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN CONJ_TAC THEN
  MATCH_MP_TAC lemma THEN MATCH_MP_TAC REAL_LT_INV THEN
  ASM_REWRITE_TAC[]);;

let RAT_LEMMA5 = prove
 (`&0 < y1 /\ &0 < y2 ==> ((x1 / y1 = x2 / y2) <=> (x1 * y2 = x2 * y1))`,
  REPEAT DISCH_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN
  MATCH_MP_TAC(TAUT `(a <=> a') /\ (b <=> b') ==> (a /\ b <=> a' /\ b')`) THEN
  CONJ_TAC THEN MATCH_MP_TAC RAT_LEMMA4 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Create trivial rational from integer or decimal, and postconvert back.    *)
(* ------------------------------------------------------------------------- *)

let REAL_INT_RAT_CONV =
  let pth = prove
   (`(&x = &x / &1) /\
     (--(&x) = --(&x) / &1) /\
     (DECIMAL x y = &x / &y) /\
     (--(DECIMAL x y) = --(&x) / &y)`,
    REWRITE_TAC[REAL_DIV_1; DECIMAL] THEN
    REWRITE_TAC[real_div; REAL_MUL_LNEG]) in
  TRY_CONV(GEN_REWRITE_CONV I [pth]);;

(* ------------------------------------------------------------------------- *)
(* Use the conversion for integer constants if both arguments are integer    *)
(* constants, as they mostly are in practice, and otherwise the general one. *)
(* ------------------------------------------------------------------------- *)

let REAL_INT_ELSE_RAT_CONV (iconv:conv) (rconv:conv) tm =
  match tm with
    Comb(Comb(_,l),r) when is_realintconst l && is_realintconst r -> iconv tm
  | _ -> rconv tm;;

(* ------------------------------------------------------------------------- *)
(* Relational operations.                                                    *)
(* ------------------------------------------------------------------------- *)

let REAL_RAT_LE_CONV =
  let pth = prove
   (`&0 < y1 ==> &0 < y2 ==> (x1 / y1 <= x2 / y2 <=> x1 * y2 <= x2 * y1)`,
    REWRITE_TAC[IMP_IMP; RAT_LEMMA4])
  and x1 = `x1:real` and x2 = `x2:real`
  and y1 = `y1:real` and y2 = `y2:real`
  and dest_le = dest_binop `(<=)`
  and dest_div = dest_binop `(/)` in
  let RAW_REAL_RAT_LE_CONV tm =
    let l,r = dest_le tm in
    let lx,ly = dest_div l
    and rx,ry = dest_div r in
    let th0 = INST [lx,x1; ly,y1; rx,x2; ry,y2] pth in
    let th1 = funpow 2 (MP_CONV REAL_INT_LT_CONV) th0 in
    let th2 = (BINOP_CONV REAL_INT_MUL_CONV THENC REAL_INT_LE_CONV)
              (rand(concl th1)) in
    TRANS th1 th2 in
   REAL_INT_ELSE_RAT_CONV REAL_INT_LE_CONV
    (BINOP_CONV REAL_INT_RAT_CONV THENC RAW_REAL_RAT_LE_CONV);;

let REAL_RAT_LT_CONV =
  let pth = prove
   (`&0 < y1 ==> &0 < y2 ==> (x1 / y1 < x2 / y2 <=> x1 * y2 < x2 * y1)`,
    REWRITE_TAC[IMP_IMP] THEN
    GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [GSYM REAL_NOT_LE] THEN
    SIMP_TAC[TAUT `(~a <=> ~b) <=> (a <=> b)`; RAT_LEMMA4])
  and x1 = `x1:real` and x2 = `x2:real`
  and y1 = `y1:real` and y2 = `y2:real`
  and dest_lt = dest_binop `(<)`
  and dest_div = dest_binop `(/)` in
  let RAW_REAL_RAT_LT_CONV tm =
    let l,r = dest_lt tm in
    let lx,ly = dest_div l
    and rx,ry = dest_div r in
    let th0 = INST [lx,x1; ly,y1; rx,x2; ry,y2] pth in
    let th1 = funpow 2 (MP_CONV REAL_INT_LT_CONV) th0 in
    let th2 = (BINOP_CONV REAL_INT_MUL_CONV THENC REAL_INT_LT_CONV)
              (rand(concl th1)) in
    TRANS th1 th2 in
   REAL_INT_ELSE_RAT_CONV REAL_INT_LT_CONV
    (BINOP_CONV REAL_INT_RAT_CONV THENC RAW_REAL_RAT_LT_CONV);;

let REAL_RAT_GE_CONV =
  GEN_REWRITE_CONV I [real_ge] THENC REAL_RAT_LE_CONV;;

let REAL_RAT_GT_CONV =
  GEN_REWRITE_CONV I [real_gt] THENC REAL_RAT_LT_CONV;;

let REAL_RAT_EQ_CONV =
  let pth = prove
   (`&0 < y1 ==> &0 < y2 ==> ((x1 / y1 = x2 / y2) <=> (x1 * y2 = x2 * y1))`,
    REWRITE_TAC[IMP_IMP; RAT_LEMMA5])
  and x1 = `x1:real` and x2 = `x2:real`
  and y1 = `y1:real` and y2 = `y2:real`
  and dest_eq = dest_binop `(=) :real->real->bool`
  and dest_div = dest_binop `(/)` in
  let RAW_REAL_RAT_EQ_CONV tm =
    let l,r = dest_eq tm in
    let lx,ly = dest_div l
    and rx,ry = dest_div r in
    let th0 = INST [lx,x1; ly,y1; rx,x2; ry,y2] pth in
    let th1 = funpow 2 (MP_CONV REAL_INT_LT_CONV) th0 in
    let th2 = (BINOP_CONV REAL_INT_MUL_CONV THENC REAL_INT_EQ_CONV)
              (rand(concl th1)) in
    TRANS th1 th2 in
   REAL_INT_ELSE_RAT_CONV REAL_INT_EQ_CONV
    (BINOP_CONV REAL_INT_RAT_CONV THENC RAW_REAL_RAT_EQ_CONV);;

let REAL_RAT_SGN_CONV =
  GEN_REWRITE_CONV I [real_sgn] THENC
  RATOR_CONV(LAND_CONV REAL_RAT_LT_CONV) THENC
  (GEN_REWRITE_CONV I [CONJUNCT1(SPEC_ALL COND_CLAUSES)] ORELSEC
   (GEN_REWRITE_CONV I [CONJUNCT2(SPEC_ALL COND_CLAUSES)] THENC
    RATOR_CONV(LAND_CONV REAL_RAT_LT_CONV) THENC
    GEN_REWRITE_CONV I [COND_CLAUSES]));;

(* ------------------------------------------------------------------------- *)
(* The unary operations; all easy.                                           *)
(* ------------------------------------------------------------------------- *)

let REAL_RAT_NEG_CONV =
  let pth = prove
   (`(--(&0) = &0) /\
     (--(--(&n)) = &n) /\
     (--(&m / &n) = --(&m) / &n) /\
     (--(--(&m) / &n) = &m / &n) /\
     (--(DECIMAL m n) = --(&m) / &n)`,
    REWRITE_TAC[real_div; REAL_INV_NEG; REAL_MUL_LNEG; REAL_NEG_NEG;
     REAL_NEG_0; DECIMAL])
  and ptm = `(--)` in
  let conv1 = GEN_REWRITE_CONV I [pth] in
  fun tm -> try conv1 tm
            with Failure _ -> try
                let l,r = dest_comb tm in
                if l = ptm && is_realintconst r && dest_realintconst r >/ num_0
                then REFL tm
                else fail()
            with Failure _ -> failwith "REAL_RAT_NEG_CONV";;

let REAL_RAT_ABS_CONV =
  let pth = prove
   (`(abs(&n) = &n) /\
     (abs(--(&n)) = &n) /\
     (abs(&m / &n) = &m / &n) /\
     (abs(--(&m) / &n) = &m / &n) /\
     (abs(DECIMAL m n) = &m / &n) /\
     (abs(--(DECIMAL m n)) = &m / &n)`,
    REWRITE_TAC[DECIMAL; REAL_ABS_DIV; REAL_ABS_NEG; REAL_ABS_NUM]) in
  GEN_REWRITE_CONV I [pth];;

let REAL_RAT_INV_CONV =
  let pth1 = prove
   (`(inv(&0) = &0) /\
     (inv(&1) = &1) /\
     (inv(-- &1) = --(&1)) /\
     (inv(&1 / &n) = &n) /\
     (inv(-- &1 / &n) = -- &n)`,
    REWRITE_TAC[REAL_INV_0; REAL_INV_1; REAL_INV_NEG;
                REAL_INV_DIV; REAL_DIV_1] THEN
    REWRITE_TAC[real_div; REAL_INV_NEG; REAL_MUL_RNEG; REAL_INV_1;
                REAL_MUL_RID])
  and pth2 = prove
   (`(inv(&n) = &1 / &n) /\
     (inv(--(&n)) = --(&1) / &n) /\
     (inv(&m / &n) = &n / &m) /\
     (inv(--(&m) / &n) = --(&n) / &m) /\
     (inv(DECIMAL m n) = &n / &m) /\
     (inv(--(DECIMAL m n)) = --(&n) / &m)`,
    REWRITE_TAC[DECIMAL; REAL_INV_DIV] THEN
    REWRITE_TAC[REAL_INV_NEG; real_div; REAL_MUL_RNEG; REAL_MUL_AC;
      REAL_MUL_LID; REAL_MUL_LNEG; REAL_INV_MUL; REAL_INV_INV]) in
  GEN_REWRITE_CONV I [pth1] ORELSEC
  GEN_REWRITE_CONV I [pth2];;

(* ------------------------------------------------------------------------- *)
(* Addition.                                                                 *)
(* ------------------------------------------------------------------------- *)

let REAL_RAT_ADD_CONV =
  let pth = prove
   (`&0 < y1 ==> &0 < y2 ==> &0 < y3 ==>
     ((x1 * y2 + x2 * y1) * y3 = x3 * y1 * y2)
     ==> (x1 / y1 + x2 / y2 = x3 / y3)`,
    REPEAT DISCH_TAC THEN
    MP_TAC RAT_LEMMA2 THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM REAL_INV_MUL; GSYM real_div] THEN
    SUBGOAL_THEN `&0 < y1 * y2 /\ &0 < y3` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> ASM_REWRITE_TAC[MATCH_MP RAT_LEMMA5 th])])
  and dest_divop = dest_binop `(/)`
  and dest_addop = dest_binop `(+)`
  and x1 = `x1:real` and x2 = `x2:real` and x3 = `x3:real`
  and y1 = `y1:real` and y2 = `y2:real` and y3 = `y3:real` in
  let RAW_REAL_RAT_ADD_CONV tm =
    let r1,r2 = dest_addop tm in
    let x1',y1' = dest_divop r1
    and x2',y2' = dest_divop r2 in
    let x1n = dest_realintconst x1' and y1n = dest_realintconst y1'
    and x2n = dest_realintconst x2' and y2n = dest_realintconst y2' in
    let x3n = x1n */ y2n +/ x2n */ y1n
    and y3n = y1n */ y2n in
    let d = gcd_num x3n y3n in
    let x3n' = quo_num x3n d and y3n' = quo_num y3n d in
    let x3n'',y3n'' = if y3n' >/ num 0 then x3n',y3n'
                      else minus_num x3n',minus_num y3n' in
    let x3' = mk_realintconst x3n'' and y3' = mk_realintconst y3n'' in
    let th0 = INST [x1',x1; y1',y1; x2',x2; y2',y2; x3',x3; y3',y3] pth in
    let th1 = funpow 3 (MP_CONV REAL_INT_LT_CONV) th0 in
    let tm2,tm3 = dest_eq(fst(dest_imp(concl th1))) in
    let th2 = (LAND_CONV (BINOP_CONV REAL_INT_MUL_CONV THENC
                          REAL_INT_ADD_CONV) THENC
               REAL_INT_MUL_CONV) tm2
    and th3 = (RAND_CONV REAL_INT_MUL_CONV THENC REAL_INT_MUL_CONV) tm3 in
    MP th1 (TRANS th2 (SYM th3)) in
   REAL_INT_ELSE_RAT_CONV REAL_INT_ADD_CONV
    (BINOP_CONV REAL_INT_RAT_CONV THENC
     RAW_REAL_RAT_ADD_CONV THENC TRY_CONV(GEN_REWRITE_CONV I [REAL_DIV_1]));;

(* ------------------------------------------------------------------------- *)
(* Subtraction.                                                              *)
(* ------------------------------------------------------------------------- *)

let REAL_RAT_SUB_CONV =
  let pth = prove
   (`x - y = x + --y`,
    REWRITE_TAC[real_sub]) in
  REAL_INT_ELSE_RAT_CONV REAL_INT_SUB_CONV
   (GEN_REWRITE_CONV I [pth] THENC
    RAND_CONV REAL_RAT_NEG_CONV THENC REAL_RAT_ADD_CONV);;

(* ------------------------------------------------------------------------- *)
(* Multiplication.                                                           *)
(* ------------------------------------------------------------------------- *)

let REAL_RAT_MUL_CONV =
  let pth_nocancel = prove
   (`(x1 / y1) * (x2 / y2) = (x1 * x2) / (y1 * y2)`,
    REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_AC])
  and pth_cancel = prove
   (`~(d1 = &0) /\ ~(d2 = &0) /\
     (d1 * u1 = x1) /\ (d2 * u2 = x2) /\
     (d2 * v1 = y1) /\ (d1 * v2 = y2)
     ==> ((x1 / y1) * (x2 / y2) = (u1 * u2) / (v1 * v2))`,
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[real_div; REAL_INV_MUL] THEN
    ONCE_REWRITE_TAC[AC REAL_MUL_AC
     `((d1 * u1) * (id2 * iv1)) * ((d2 * u2) * id1 * iv2) =
      (u1 * u2) * (iv1 * iv2) * (id2 * d2) * (id1 * d1)`] THEN
    ASM_SIMP_TAC[REAL_MUL_LINV; REAL_MUL_RID])
  and dest_divop = dest_binop `(/)`
  and dest_mulop = dest_binop `(*)`
  and x1 = `x1:real` and x2 = `x2:real`
  and y1 = `y1:real` and y2 = `y2:real`
  and u1 = `u1:real` and u2 = `u2:real`
  and v1 = `v1:real` and v2 = `v2:real`
  and d1 = `d1:real` and d2 = `d2:real` in
  let RAW_REAL_RAT_MUL_CONV tm =
    let r1,r2 = dest_mulop tm in
    let x1',y1' = dest_divop r1
    and x2',y2' = dest_divop r2 in
    let x1n = dest_realintconst x1' and y1n = dest_realintconst y1'
    and x2n = dest_realintconst x2' and y2n = dest_realintconst y2' in
    let d1n = gcd_num x1n y2n
    and d2n = gcd_num x2n y1n in
    if d1n =/ num_1 && d2n =/ num_1 then
      let th0 = INST [x1',x1; y1',y1; x2',x2; y2',y2] pth_nocancel in
      let th1 = BINOP_CONV REAL_INT_MUL_CONV (rand(concl th0)) in
      TRANS th0 th1
    else
      let u1n = quo_num x1n d1n
      and u2n = quo_num x2n d2n
      and v1n = quo_num y1n d2n
      and v2n = quo_num y2n d1n in
      let u1' = mk_realintconst u1n
      and u2' = mk_realintconst u2n
      and v1' = mk_realintconst v1n
      and v2' = mk_realintconst v2n
      and d1' = mk_realintconst d1n
      and d2' = mk_realintconst d2n in
      let th0 = INST [x1',x1; y1',y1; x2',x2; y2',y2;
                      u1',u1; v1',v1; u2',u2; v2',v2; d1',d1; d2',d2]
                     pth_cancel in
      let th1 = EQT_ELIM(REAL_INT_REDUCE_CONV(lhand(concl th0))) in
      let th2 = MP th0 th1 in
      let th3 = BINOP_CONV REAL_INT_MUL_CONV (rand(concl th2)) in
      TRANS th2 th3 in
   REAL_INT_ELSE_RAT_CONV REAL_INT_MUL_CONV
    (BINOP_CONV REAL_INT_RAT_CONV THENC
     RAW_REAL_RAT_MUL_CONV THENC TRY_CONV(GEN_REWRITE_CONV I [REAL_DIV_1]));;

(* ------------------------------------------------------------------------- *)
(* Division.                                                                 *)
(* ------------------------------------------------------------------------- *)

let REAL_RAT_DIV_CONV =
  let pth = prove
   (`x / y = x * inv(y)`,
    REWRITE_TAC[real_div]) in
  GEN_REWRITE_CONV I [pth] THENC
  RAND_CONV REAL_RAT_INV_CONV THENC REAL_RAT_MUL_CONV;;

(* ------------------------------------------------------------------------- *)
(* Powers.                                                                   *)
(* ------------------------------------------------------------------------- *)

let REAL_RAT_POW_CONV =
  let pth = prove
   (`(x / y) pow n = (x pow n) / (y pow n)`,
    REWRITE_TAC[REAL_POW_DIV]) in
  REAL_INT_POW_CONV ORELSEC
  (LAND_CONV REAL_INT_RAT_CONV THENC
   GEN_REWRITE_CONV I [pth] THENC
   BINOP_CONV REAL_INT_POW_CONV);;

(* ------------------------------------------------------------------------- *)
(* Max and min.                                                              *)
(* ------------------------------------------------------------------------- *)

let REAL_RAT_MAX_CONV =
  REWR_CONV real_max THENC
  RATOR_CONV(RATOR_CONV(RAND_CONV REAL_RAT_LE_CONV)) THENC
  GEN_REWRITE_CONV I [COND_CLAUSES];;

let REAL_RAT_MIN_CONV =
  REWR_CONV real_min THENC
  RATOR_CONV(RATOR_CONV(RAND_CONV REAL_RAT_LE_CONV)) THENC
  GEN_REWRITE_CONV I [COND_CLAUSES];;

(* ------------------------------------------------------------------------- *)
(* Everything.                                                               *)
(* ------------------------------------------------------------------------- *)

let real_rat_red_conv_list =
  [`x <= y`,REAL_RAT_LE_CONV;
   `x < y`,REAL_RAT_LT_CONV;
   `x >= y`,REAL_RAT_GE_CONV;
   `x > y`,REAL_RAT_GT_CONV;
   `x:real = y`,REAL_RAT_EQ_CONV;
   `--x`,CHANGED_CONV REAL_RAT_NEG_CONV;
   `real_sgn(x)`,REAL_RAT_SGN_CONV;
   `abs(x)`,REAL_RAT_ABS_CONV;
   `inv(x)`,REAL_RAT_INV_CONV;
   `x + y`,REAL_RAT_ADD_CONV;
   `x - y`,REAL_RAT_SUB_CONV;
   `x * y`,REAL_RAT_MUL_CONV;
   `x / y`,CHANGED_CONV REAL_RAT_DIV_CONV;
   `x pow n`,REAL_RAT_POW_CONV;
   `max x y`,REAL_RAT_MAX_CONV;
   `min x y`,REAL_RAT_MIN_CONV];;

let REAL_RAT_RED_CONV =
  let gconv_net = itlist (uncurry net_of_conv) real_rat_red_conv_list
    (basic_net()) in
  REWRITES_CONV gconv_net;;

let REAL_RAT_REDUCE_CONV = DEPTH_CONV REAL_RAT_RED_CONV;;

let real_rat_compute_add_convs =
  let convlist = map (fun pat,the_conv ->
    let c,args = strip_comb pat in (c,length args,the_conv))
    real_rat_red_conv_list in
  fun (compset:Compute.compset) ->
    itlist (fun newc () -> Compute.add_conv newc compset) convlist ();;

let REAL_RAT_COMPUTE_CONV =
  let cs = Compute.bool_compset () in
  Compute.set_skip cs `COND: bool -> A -> A -> A` (Some 1);
  real_rat_compute_add_convs cs;
  Compute.WEAK_CBV_CONV cs;;

(* ------------------------------------------------------------------------- *)
(* Real normalizer dealing with rational constants.                          *)
(* ------------------------------------------------------------------------- *)

let REAL_POLY_NEG_CONV,REAL_POLY_ADD_CONV,REAL_POLY_SUB_CONV,
    REAL_POLY_MUL_CONV,REAL_POLY_POW_CONV,REAL_POLY_CONV =
  SEMIRING_NORMALIZERS_CONV REAL_POLY_CLAUSES REAL_POLY_NEG_CLAUSES
   (is_ratconst,
    REAL_RAT_ADD_CONV,REAL_RAT_MUL_CONV,REAL_RAT_POW_CONV)
   (<);;

(* ------------------------------------------------------------------------- *)
(* Extend normalizer to handle "inv" and division by rational constants, and *)
(* normalize inside nested "max", "min" and "abs" terms.                     *)
(* ------------------------------------------------------------------------- *)

let REAL_POLY_CONV =
  let neg_tm = `(--):real->real`
  and inv_tm = `inv:real->real`
  and add_tm = `(+):real->real->real`
  and sub_tm = `(-):real->real->real`
  and mul_tm = `(*):real->real->real`
  and div_tm = `(/):real->real->real`
  and pow_tm = `(pow):real->num->real`
  and abs_tm = `abs:real->real`
  and max_tm = `max:real->real->real`
  and min_tm = `min:real->real->real`
  and div_conv = REWR_CONV real_div in
  let rec REAL_POLY_CONV tm =
    if not(is_comb tm) || is_ratconst tm then REFL tm else
    let lop,r = dest_comb tm in
    if lop = neg_tm then
      let th1 = AP_TERM lop (REAL_POLY_CONV r) in
      TRANS th1 (REAL_POLY_NEG_CONV (rand(concl th1)))
    else if lop = inv_tm then
      let th1 = AP_TERM lop (REAL_POLY_CONV r) in
      TRANS th1 (TRY_CONV REAL_RAT_INV_CONV (rand(concl th1)))
    else if lop = abs_tm then
      AP_TERM lop (REAL_POLY_CONV r)
    else if not(is_comb lop) then REFL tm else
    let op,l = dest_comb lop in
    if op = pow_tm then
      let th1 = AP_THM (AP_TERM op (REAL_POLY_CONV l)) r in
      TRANS th1 (TRY_CONV REAL_POLY_POW_CONV (rand(concl th1)))
    else if op = add_tm || op = mul_tm || op = sub_tm then
      let th1 = MK_COMB(AP_TERM op (REAL_POLY_CONV l),
                        REAL_POLY_CONV r) in
      let fn = if op = add_tm then REAL_POLY_ADD_CONV
               else if op = mul_tm then REAL_POLY_MUL_CONV
               else REAL_POLY_SUB_CONV in
      TRANS th1 (fn (rand(concl th1)))
    else if op = div_tm then
      let th1 = div_conv tm in
      TRANS th1 (REAL_POLY_CONV (rand(concl th1)))
    else if op = min_tm || op = max_tm then
      MK_COMB(AP_TERM op (REAL_POLY_CONV l),REAL_POLY_CONV r)
    else REFL tm in
  (* As in the generic conversion, alpha-equivalent abstractions are first *)
  (* made identical, so that alpha-equivalent terms are the same variable. *)
  fun tm -> let tm' = hd(alpha_share [tm]) in
            if tm' == tm then REAL_POLY_CONV tm
            else TRANS (ALPHA tm tm') (REAL_POLY_CONV tm');;

(* ------------------------------------------------------------------------- *)
(* Basic ring and ideal conversions.                                         *)
(* ------------------------------------------------------------------------- *)

let REAL_RING,real_ideal_cofactors =
  let REAL_INTEGRAL = prove
   (`(!x. &0 * x = &0) /\
     (!x y z. (x + y = x + z) <=> (y = z)) /\
     (!w x y z. (w * y + x * z = w * z + x * y) <=> (w = x) \/ (y = z))`,
    REWRITE_TAC[MULT_CLAUSES; EQ_ADD_LCANCEL] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ;
                GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
    ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN
    REWRITE_TAC[GSYM REAL_ENTIRE] THEN REAL_ARITH_TAC)
  and REAL_RABINOWITSCH = prove
   (`!x y:real. ~(x = y) <=> ?z. (x - y) * z = &1`,
    REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM REAL_SUB_0] THEN
    MESON_TAC[REAL_MUL_RINV; REAL_MUL_LZERO; REAL_ARITH `~(&1 = &0)`])
  and init = GEN_REWRITE_CONV ONCE_DEPTH_CONV [DECIMAL]
  and real_ty = `:real` in
  let pure,ideal =
    RING_AND_IDEAL_CONV
        (rat_of_term,term_of_rat,REAL_RAT_EQ_CONV,
         `(--):real->real`,`(+):real->real->real`,`(-):real->real->real`,
         `(inv):real->real`,`(*):real->real->real`,`(/):real->real->real`,
         `(pow):real->num->real`,
         REAL_INTEGRAL,REAL_RABINOWITSCH,REAL_POLY_CONV) in
  (fun tm -> let th = init tm in EQ_MP (SYM th) (pure(rand(concl th)))),
  (fun tms tm -> if forall (fun t -> type_of t = real_ty) (tm::tms)
                 then ideal tms tm
                 else failwith
                   "real_ideal_cofactors: not all terms have type :real");;

(* ------------------------------------------------------------------------- *)
(* Conversion for ideal membership.                                          *)
(* ------------------------------------------------------------------------- *)

let REAL_IDEAL_CONV =
  let mk_add = mk_binop `( + ):real->real->real`
  and mk_mul = mk_binop `( * ):real->real->real` in
  fun tms tm ->
    let cfs = real_ideal_cofactors tms tm in
    let tm' = end_itlist mk_add (map2 mk_mul cfs tms) in
    let th = REAL_POLY_CONV tm and th' = REAL_POLY_CONV tm' in
    TRANS th (SYM th');;

(* ------------------------------------------------------------------------- *)
(* Further specialize GEN_REAL_ARITH and REAL_ARITH (final versions).        *)
(* ------------------------------------------------------------------------- *)

let GEN_REAL_ARITH PROVER =
  GEN_REAL_ARITH
   (term_of_rat,
    REAL_RAT_EQ_CONV,REAL_RAT_GE_CONV,REAL_RAT_GT_CONV,
    REAL_POLY_CONV,REAL_POLY_NEG_CONV,REAL_POLY_ADD_CONV,REAL_POLY_MUL_CONV,
    PROVER);;

let REAL_ARITH =
  let init = GEN_REWRITE_CONV ONCE_DEPTH_CONV [DECIMAL]
  and pure = GEN_REAL_ARITH REAL_LINEAR_PROVER in
  fun tm ->
    try
      let th = init tm in EQ_MP (SYM th) (pure(rand(concl th)))
    with Failure m ->
      failwith ("REAL_ARITH " ^ string_of_small_term tm ^ ": " ^ m);;

let REAL_ARITH_TAC = CONV_TAC REAL_ARITH;;

(* ------------------------------------------------------------------------- *)
(* GEN_ASM_ARITH_TAC ty rels ops tac, as used for ASM_REAL_ARITH_TAC,        *)
(* ASM_INT_ARITH_TAC and ASM_ARITH_TAC, first tries tac with only the        *)
(* arithmetic assumptions (boolean combinations of the relations rels over   *)
(* ty) that share an atom with the goal, directly or through other such      *)
(* assumptions, where the atoms are the maximal subterms that are neither    *)
(* built by ops nor numerals. Only if that fails does it use all the         *)
(* assumptions that are not universally quantified, as these tactics did. In *)
(* a big context that is much faster, and every goal proved before is still  *)
(* proved.                                                                   *)
(* ------------------------------------------------------------------------- *)

let GEN_ASM_ARITH_TAC ty rels ops (tac:tactic) : tactic =
  let f_tm = mk_const("F",[]) in
  let is_rel tm =
    match tm with
      Comb(Comb(Const(s,_),l),_) -> mem s rels && type_of l = ty
    | _ -> false in
  let rec is_arith tm =
    if is_neg tm then is_arith(rand tm)
    else if is_conj tm || is_disj tm || is_imp tm || is_iff tm
    then is_arith(lhand tm) && is_arith(rand tm)
    else is_rel tm in
  let rec term_atoms tm acc =
    if is_numeral tm then acc else
    match strip_comb tm with
      Const(s,_),args when mem s ops -> itlist term_atoms args acc
    | _ -> insert tm acc in
  let rec atoms tm acc =
    if is_neg tm then atoms (rand tm) acc
    else if is_conj tm || is_disj tm || is_imp tm || is_iff tm
    then atoms (lhand tm) (atoms (rand tm) acc)
    else if is_rel tm then term_atoms (lhand tm) (term_atoms (rand tm) acc)
    else acc in
  let rec relevant ats tths =
    let tths1,tths2 = partition (fun (_,a) -> exists (C mem ats) a) tths in
    if tths1 = [] then [] else
    map fst tths1 @ relevant (itlist (union o snd) tths1 ats) tths2 in
  let full = REPEAT(FIRST_X_ASSUM(MP_TAC o check (not o is_forall o concl))) THEN
             tac in
  fun (asl,w as g) ->
    let ths = filter (not o is_forall o concl) (map snd asl) in
    let tths = map (fun th -> th,atoms (concl th) [])
                   (filter (is_arith o concl) ths) in
    let rel = relevant (atoms w []) tths in
    if length rel = length ths || exists (fun th -> concl th = f_tm) ths
    then full g else
    try (MAP_EVERY MP_TAC rel THEN tac) g with Failure _ -> full g;;

let ASM_REAL_ARITH_TAC =
  GEN_ASM_ARITH_TAC `:real` ["="; "real_lt"; "real_le"; "real_gt"; "real_ge"]
   ["real_add"; "real_sub"; "real_mul"; "real_neg"; "real_abs"; "real_max";
    "real_min"; "real_pow"; "real_div"; "real_inv"; "real_of_num"]
   REAL_ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* A few handy equivalential forms of transitivity.                          *)
(* ------------------------------------------------------------------------- *)

let REAL_LE_TRANS_LE = prove
 (`!x y:real. x <= y <=> (!z. y <= z ==> x <= z)`,
  MESON_TAC[REAL_LE_TRANS; REAL_LE_REFL]);;

let REAL_LE_TRANS_LTE = prove
 (`!x y:real. x <= y <=> (!z. y < z ==> x <= z)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y + (x - y) / &2`) THEN REAL_ARITH_TAC);;

let REAL_LE_TRANS_LT = prove
 (`!x y:real. x <= y <=> (!z. y < z ==> x < z)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y + (x - y) / &2`) THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A simple "field" rule.                                                    *)
(* ------------------------------------------------------------------------- *)

let REAL_FIELD =
  let norm_net =
    itlist (net_of_thm false o SPEC_ALL)
     [FORALL_SIMP; EXISTS_SIMP; real_div; REAL_INV_INV; REAL_INV_MUL;
      REAL_POW_ADD]
    (net_of_conv
      `inv((x:real) pow n)`
      (REWR_CONV(GSYM REAL_POW_INV) o check (is_numeral o rand o rand))
      empty_net)
  and easy_nz_conv =
    LAND_CONV
     (GEN_REWRITE_CONV TRY_CONV [MESON[REAL_POW_EQ_0; REAL_OF_NUM_EQ]
       `~(x pow n = &0) <=>
        ~((x:real) = &0) \/ (&n = &0) \/ ~(x pow n = &0)`]) THENC
    TRY_CONV(LAND_CONV REAL_RAT_REDUCE_CONV THENC
             GEN_REWRITE_CONV I [TAUT `(T ==> p) <=> p`]) in
  (* Alpha-equivalent abstractions are made identical, so that inverses of  *)
  (* alpha-equivalent terms are treated as inverses of the same term.       *)
  let prenex_conv =
    TOP_DEPTH_CONV BETA_CONV THENC
    ALPHA_SHARE_CONV THENC
    NUM_REDUCE_CONV THENC
    TOP_DEPTH_CONV(REWRITES_CONV norm_net) THENC
    NNFC_CONV THENC DEPTH_BINOP_CONV `(/\)` CONDS_CELIM_CONV THENC
    PRENEX_CONV THENC
    ONCE_REWRITE_CONV[REAL_ARITH `x < y <=> x < y /\ ~(x = y)`]
  and setup_conv = NNF_CONV THENC WEAK_CNF_CONV THENC CONJ_CANON_CONV
  and core_rule t = try REAL_RING t with Failure _ -> REAL_ARITH t
  and is_inv =
    let inv_tm = `inv:real->real`
    and is_div = is_binop `(/):real->real->real` in
    fun tm -> (is_div tm || (is_comb tm && rator tm = inv_tm)) &&
              not(is_ratconst(rand tm)) in
  let BASIC_REAL_FIELD tm =
    let is_freeinv t = is_inv t && free_in t tm in
    let itms = setify(map rand (find_terms is_freeinv tm)) in
    let hyps = map
     (fun t -> CONV_RULE easy_nz_conv (SPEC t REAL_MUL_RINV)) itms in
    let tm' = itlist (fun th t -> mk_imp(concl th,t)) hyps tm in
    let th1 = setup_conv tm' in
    let cjs = conjuncts(rand(concl th1)) in
    let ths = map core_rule cjs in
    let th2 = EQ_MP (SYM th1) (end_itlist CONJ ths) in
    rev_itlist (C MP) hyps th2 in
  fun tm ->
    let th0 = prenex_conv tm in
    let tm0 = rand(concl th0) in
    let avs,bod = strip_forall tm0 in
    let th1 = setup_conv bod in
    let ths = map BASIC_REAL_FIELD (conjuncts(rand(concl th1))) in
    EQ_MP (SYM th0) (GENL avs (EQ_MP (SYM th1) (end_itlist CONJ ths)));;

(* ------------------------------------------------------------------------- *)
(* Useful monotone mappings between R and (-1,1)                             *)
(* ------------------------------------------------------------------------- *)

let REAL_SHRINK_RANGE = prove
 (`!x. abs(x / (&1 + abs x)) < &1`,
  GEN_TAC THEN
  REWRITE_TAC[REAL_ABS_DIV; REAL_ARITH `abs(&1 + abs x) = &1 + abs x`] THEN
  SIMP_TAC[REAL_LT_LDIV_EQ; REAL_ARITH `&0 < &1 + abs x`] THEN
  REAL_ARITH_TAC);;

let REAL_SHRINK_LT = prove
 (`!x y. x / (&1 + abs x) < y / (&1 + abs y) <=> x < y`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC(REAL_ARITH
   `(&0 < x' <=> &0 < x) /\ (&0 < y' <=> &0 < y) /\
    (abs x' < abs y' <=> abs x < abs y) /\ (abs y' < abs x' <=> abs y < abs x)
    ==> (x' < y' <=> x < y)`) THEN
  SIMP_TAC[REAL_LT_RDIV_EQ; REAL_ARITH `&0 < &1 + abs x`; REAL_MUL_LZERO] THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`y:real`; `x:real`] THEN
  REWRITE_TAC[MESON[] `(!x y. P x y /\ P y x) <=> (!x y. P x y)`] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REAL_ABS_DIV; REAL_ARITH `abs(&1 + abs x) = &1 + abs x`] THEN
  SIMP_TAC[REAL_LT_RDIV_EQ; REAL_ARITH `&0 < &1 + abs x`] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `a / b * c:real = (a * c) / b`] THEN
  SIMP_TAC[REAL_LT_LDIV_EQ; REAL_ARITH `&0 < &1 + abs x`] THEN
  REAL_ARITH_TAC);;

let REAL_SHRINK_LE = prove
 (`!x y. x / (&1 + abs x) <= y / (&1 + abs y) <=> x <= y`,
  REWRITE_TAC[GSYM REAL_NOT_LT; REAL_SHRINK_LT]);;

let REAL_SHRINK_EQ = prove
 (`!x y. x / (&1 + abs x) = y / (&1 + abs y) <=> x = y`,
  REWRITE_TAC[GSYM REAL_LE_ANTISYM; REAL_SHRINK_LE]);;

let REAL_SHRINK_GALOIS = prove
 (`!x y. x / (&1 + abs x) = y <=> abs y < &1 /\ y / (&1 - abs y) = x`,
  REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[REAL_SHRINK_RANGE] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `abs(&1 + abs x) = &1 + abs x`;
               REAL_ARITH `abs y < &1 ==> abs(&1 - abs y) = &1 - abs y`] THEN
  MATCH_MP_TAC(REAL_ARITH `x * inv y * inv z = x * &1 ==> x / y / z = x`) THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC(REAL_FIELD `x * y = &1 ==> inv x * inv y = &1`) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

let REAL_GROW_SHRINK = prove
 (`!x. x / (&1 + abs x) / (&1 - abs(x / (&1 + abs x))) = x`,
  MESON_TAC[REAL_SHRINK_GALOIS; REAL_SHRINK_RANGE]);;

let REAL_SHRINK_GROW_EQ = prove
 (`!x. x / (&1 - abs x) / (&1 + abs(x / (&1 - abs x))) = x <=> abs x < &1`,
  MESON_TAC[REAL_SHRINK_GALOIS; REAL_SHRINK_RANGE]);;

let REAL_SHRINK_GROW = prove
 (`!x. abs x < &1
       ==> x / (&1 - abs x) / (&1 + abs(x / (&1 - abs x))) = x`,
  REWRITE_TAC[REAL_SHRINK_GROW_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Rational constants (and decimals) are values for the SMT rule, which      *)
(* evaluates these operations on them.                                       *)
(* ------------------------------------------------------------------------- *)

extend_smt_values
 (fun tm -> is_ratconst tm ||
            (match tm with
               Comb(Comb(Const("DECIMAL",_),_),_) -> true
             | _ -> false))
 real_rat_red_conv_list;;

(* ------------------------------------------------------------------------- *)
(* Linear arithmetic for the SMT rule (see "smt.ml"). This starts with a     *)
(* solver for linear constraints over the reals, given as theorems with      *)
(* conclusions p = &0, p >= &0 or p > &0 for normalized polynomials p. It    *)
(* works like the linear prover behind REAL_ARITH: Gaussian elimination for  *)
(* the equations, then Fourier-Motzkin elimination for the inequalities.     *)
(* Each derived constraint is a linear combination of those given, and comes *)
(* with the coefficients of that (worked out only when wanted). So a         *)
(* refutation is a combination of the theorems that adds up to a false       *)
(* constraint between numbers, and it is proved by scaling the theorems      *)
(* used, adding them, and normalizing the sum once. But if the constraints   *)
(* are consistent the result is a model instead, as a function evaluating    *)
(* any such p: values are chosen for the variables in the reverse order to   *)
(* that in which they were eliminated, each consistent with the constraints  *)
(* it was eliminated from. Integers are chosen where possible, and otherwise *)
(* arbitrary variables are made different, to avoid accidental equalities.   *)
(* The function "kind" picks out variables to be eliminated first, and so    *)
(* given values last: the least possible value if it returns 1, and the      *)
(* greatest if 2.                                                            *)
(*                                                                           *)
(* Polynomials are normalized as by REAL_POLY_CONV, but first by a version   *)
(* of it whose arithmetic on coefficients works only for integers: that is   *)
(* usually all there is to do, and several times faster.                     *)
(* ------------------------------------------------------------------------- *)

let SMT_POLY_CONV =
  let _,_,_,_,_,conv = SEMIRING_NORMALIZERS_CONV
    REAL_POLY_CLAUSES REAL_POLY_NEG_CLAUSES
    (is_realintconst,REAL_INT_ADD_CONV,REAL_INT_MUL_CONV,REAL_INT_POW_CONV)
    (<) in
  conv THENC REAL_POLY_CONV;;

type smt_linear = Smt_refuted of (int,num)func Lazy.t
                | Smt_model of (term,num)func;;

let smt_linear =
  let one_tm = `&1:real` and zero_tm = `&0:real`
  and add_tm = `(+):real->real->real` and mul_tm = `(*):real->real->real`
  and x_tm = `x:real` and y_tm = `y:real` and c_tm = `c:real`
  and n_tm = `n:num` in
  let pth = REWRITE_RULE[GSYM real_ge] (SPEC n_tm REAL_POS)
  and pth_0 = REAL_ARITH `&0:real >= &0`
  and pth_eq = prove
   (`x:real = &0 ==> y >= &0 ==> c * x + y >= &0`,
    SIMP_TAC[REAL_MUL_RZERO; REAL_ADD_LID])
  and pth_ge = prove
   (`x:real >= &0 ==> y >= &0 ==> &n * x + y >= &0`,
    SIMP_TAC[real_ge; REAL_LE_ADD; REAL_LE_MUL; REAL_POS])
  and pth_gt = prove
   (`x:real > &0 ==> y >= &0 ==> &n * x + y >= &0`,
    SIMP_TAC[real_ge; real_gt; REAL_LE_ADD; REAL_LE_MUL; REAL_POS;
             REAL_LT_IMP_LE])
  and pth_strict = prove
   (`x:real > &0 ==> y >= &0 ==> (&n + &1) * x + y > &0`,
    SIMP_TAC[real_ge; real_gt; REAL_LTE_ADD; REAL_LT_MUL;
             REAL_ARITH `&0:real < &n + &1`]) in
  (* Linear forms: sums of multiples of terms or, in certificates, of the
     numbers of the constraints given *)
  let linear_add e1 e2 = combine (+/) (fun z -> z =/ num_0) e1 e2
  and coeff v e = tryapplyd e v num_0 in
  let mix c1 e1 c2 e2 =
    let scale c e = if c =/ num_1 then e else mapf (fun x -> c */ x) e in
    linear_add (scale c1 e1) (scale c2 e2) in
  let rec lin_of_hol tm =
    if tm = zero_tm then undefined
    else if not (is_comb tm) then (tm |=> num 1)
    else if is_ratconst tm then (one_tm |=> rat_of_term tm) else
    let lop,r = dest_comb tm in
    if not (is_comb lop) then (tm |=> num 1) else
    let op,l = dest_comb lop in
    if op = add_tm then linear_add (lin_of_hol l) (lin_of_hol r)
    else if op = mul_tm && is_ratconst l then (r |=> rat_of_term l)
    else (tm |=> num 1) in
  let eval value e =
    foldl (fun a x c -> if x = one_tm then a +/ c else a +/ c */ value x)
          num_0 e in
  (* A constraint with no variables whose constant fails the test p *)
  let contradictory p (e,_) =
    is_undefined (undefine one_tm e) && not(p(coeff one_tm e)) in
  (* A value between the bounds lo and hi, if any, each (value,strict):
     the least possible if k = 1 and the greatest if k = 2 *)
  let pick k lo hi off =
    match k,lo,hi with
      1,(l,false)::_,_ -> l
    | 2,_,(h,false)::_ -> h
    | _,[],[] -> off
    | _,(l,_)::_,[] -> floor_num l +/ num 1 +/ off
    | _,[],(h,_)::_ -> ceiling_num h -/ num 1 -/ off
    | _,(l,sl)::_,(h,sh)::_ ->
        let ok x = (if sl then x >/ l else x >=/ l) &&
                   (if sh then x </ h else x <=/ h) in
        let m = (l +/ h) // num 2 in
        let c = floor_num m in
        if ok c then c else if ok (c +/ num 1) then c +/ num 1 else m in
  (* The inequalities (les,lts) that are false as they stand, if any *)
  let refuted (les,lts) k =
    try Smt_refuted(snd(find (contradictory (fun x -> x >/ num_0)) lts))
    with Failure _ ->
    try Smt_refuted(snd(find (contradictory (fun x -> x >=/ num_0)) les))
    with Failure _ -> k() in
  (* Keep count of the inequalities in which each variable occurs
     positively and negatively: add d to the counts for those in l *)
  let count counts d l =
    List.iter (fun (e,_) ->
      foldl (fun () x c ->
        let p,n = try Hashtbl.find counts x with Not_found -> 0,0 in
        Hashtbl.replace counts x
         (if c >/ num_0 then p + d,n else p,n + d)) () e) l in
  let rec inequalities kind gen counts vars (les,lts) =
    if vars = [] then Smt_model undefined else
    if length les + length lts > 5000
    then failwith "too many inequalities" else
    (* Eliminate the variable giving fewest new inequalities *)
    let blowup v =
      let p,n = try Hashtbl.find counts v with Not_found -> 0,0 in p * n in
    let special = filter (fun v -> kind v <> 0) vars in
    let v =
      if special <> [] then
        find (fun v -> not (exists (fun w -> w <> v && free_in v w) special))
             special
      else itlist (fun v b -> if blowup v < blowup b then v else b)
                  (tl vars) (hd vars) in
    let addup (e1,p1) (e2,p2) acc =
      let c1 = abs_num(coeff v e2) and c2 = abs_num(coeff v e1) in
      (mix c1 e1 c2 e2,
       lazy(mix c1 (Lazy.force p1) c2 (Lazy.force p2)))::acc in
    let les0,les1 = partition (fun (e,_) -> coeff v e =/ num_0) les
    and lts0,lts1 = partition (fun (e,_) -> coeff v e =/ num_0) lts in
    let lesp,lesn = partition (fun (e,_) -> coeff v e >/ num_0) les1
    and ltsp,ltsn = partition (fun (e,_) -> coeff v e >/ num_0) lts1 in
    let les' = itlist (fun ep1 -> itlist (addup ep1) lesp) lesn []
    and lts' = itlist (fun ep1 -> itlist (addup ep1) (lesp@ltsp)) ltsn
                      (itlist (fun ep1 -> itlist (addup ep1) lesn) ltsp []) in
    refuted (les',lts') (fun () ->
    (* Only the new ones with variables in them need be kept *)
    let proper = filter
     (fun (e,_) -> not (is_undefined (undefine one_tm e))) in
    let les' = proper les' and lts' = proper lts' in
    count counts (-1) (les1 @ lts1); count counts 1 (les' @ lts');
    match inequalities kind gen counts (subtract vars [v])
                       (les' @ les0,lts' @ lts0) with
      Smt_model m ->
        let value x = tryapplyd m x (gen x) in
        let bounds strict =
          map (fun (e,_) ->
            minus_num(eval value (undefine v e)) // coeff v e,strict) in
        let lo = sort (fun (x,s) (y,s') -> x >/ y || x =/ y && s)
                      (bounds false lesp @ bounds true ltsp)
        and hi = sort (fun (x,s) (y,s') -> x </ y || x =/ y && s)
                      (bounds false lesn @ bounds true ltsn) in
        Smt_model((v |-> pick (kind v) lo hi (gen v)) m)
    | r -> r) in
  let rec equations kind gen (eqs,les,lts) =
    match eqs with
      [] -> refuted (les,lts) (fun () ->
              let vars = subtract
               (itlist (union o dom o fst) (les@lts) []) [one_tm] in
              let counts = Hashtbl.create 100 in
              count counts 1 (les @ lts);
              inequalities kind gen counts vars (les,lts))
    | (e,p)::es ->
        if is_undefined e then equations kind gen (es,les,lts) else
        let e' = undefine one_tm e in
        (* A false equation between numbers: make the constant negative *)
        if is_undefined e' then
          let k = minus_num(apply e one_tm) in
          Smt_refuted(lazy(mapf (fun x -> k */ x) (Lazy.force p))) else
        let x,c = choose e' in
        let xform(t,q as inp) =
          let d = coeff x t in
          if d =/ num_0 then inp else
          let k = minus_num d */ abs_num c // c and c' = abs_num c in
          mix k e c' t,lazy(mix k (Lazy.force p) c' (Lazy.force q)) in
        match equations kind gen
                        (map xform es,map xform les,map xform lts) with
          Smt_model m ->
            let value y = tryapplyd m y (gen y) in
            Smt_model((x |-> minus_num(eval value (undefine x e)) // c) m)
        | r -> r in
  (* The theorems ths.(i) multiplied by the numbers cert(i), positive except
     perhaps for equations, add up to a false constraint k >= &0, or k > &0
     if some inequality among them is strict. The numbers are made integers
     first, and one strict inequality (if any) is added last *)
  let refutation ths cert =
    let d = foldl (fun a _ c -> lcm_num a (denominator c)) (num 1) cert in
    let add strict (i,c) acc =
      let th = ths.(i) and k = c */ d in
      let pth,inst =
        match concl th with
          Comb(Comb(Const("=",_),_),_) -> pth_eq,(term_of_rat k,c_tm)
        | Comb(Comb(Const("real_ge",_),_),_) -> pth_ge,(mk_numeral k,n_tm)
        | _ -> if strict then pth_strict,(mk_numeral(k -/ num 1),n_tm)
               else pth_gt,(mk_numeral k,n_tm) in
      MP (MP (INST [lhand(concl th),x_tm; lhand(concl acc),y_tm; inst] pth)
             th) acc in
    let lts,rest = partition
     (fun (i,_) -> fst(dest_const(rator(rator(concl ths.(i))))) = "real_gt")
     (graph cert) in
    let th = match lts with
               [] -> itlist (add false) rest pth_0
             | l::ls -> add true l (itlist (add false) (ls @ rest) pth_0) in
    CONV_RULE (LAND_CONV SMT_POLY_CONV THENC REAL_RAT_REDUCE_CONV) th in
  let is_alien tm =
    match tm with
      Comb(Const("real_of_num",_),n) when not(is_numeral n) -> true
    | _ -> false in
  fun kind ths ->
    let eq,ineq = partition (is_eq o concl) ths in
    let le,lt = partition
     (fun th -> fst(dest_const(rator(rator(concl th)))) = "real_ge") ineq in
    let pols = map (lin_of_hol o lhand o concl) in
    let eq_pols = pols eq and le_pols = pols le and lt_pols = pols lt in
    let aliens = filter is_alien
      (itlist (union o dom) (eq_pols @ le_pols @ lt_pols) []) in
    let le' = le @ map (fun a -> INST [rand a,n_tm] pth) aliens
    and le_pols' = le_pols @ map (fun v -> (v |=> num 1)) aliens in
    let number k l = map2 (fun n p -> p,lazy(n |=> num 1))
                          (k--(k + length l - 1)) l in
    let table = Hashtbl.create 100 in
    let gen x =
      try Hashtbl.find table x with Not_found ->
      let v = num(10007 + 9973 * Hashtbl.length table) in
      Hashtbl.add table x v; v in
    match equations kind gen
     (number 0 eq_pols,number (length eq) le_pols',
      number (length eq + length le') lt_pols) with
      Smt_refuted cert ->
        Some(refutation (Array.of_list (eq @ le' @ lt)) (Lazy.force cert)),
        (fun p -> num_0)
    | Smt_model m ->
        None,(fun p -> eval (fun x -> tryapplyd m x (gen x)) (lin_of_hol p));;

(* ------------------------------------------------------------------------- *)
(* The theory solver for linear arithmetic, over the reals and over other    *)
(* types by way of the reals. It is given tables describing the types and    *)
(* their operations, which extend_smt_arith (below, where they are           *)
(* explained) builds up: for the reals and the natural numbers in this file, *)
(* and for the integers in "int.ml". Each literal is mapped to a normalized  *)
(* inequality or equation over the reals (using discreteness for num and     *)
(* int, where x < y becomes x + 1 <= y), and the resulting set is passed to  *)
(* the solver above. The hypotheses of a refutation are the literals         *)
(* actually used.                                                            *)
(*                                                                           *)
(* Maximal non-arithmetic subterms ("aliens") are treated as variables, but  *)
(* those in the same congruence class are all replaced by one term before a  *)
(* literal is normalized, which is how equalities found by congruence        *)
(* closure reach this solver. Products of aliens are variables to it as      *)
(* well, so it is also told that such a product is equal to the result of    *)
(* replacing the terms in it by sums or products that they are equated with. *)
(*                                                                           *)
(* In the other direction, suppose terms s and t are arguments of functions  *)
(* in the same congruence class (e.g. of the same function, with any earlier *)
(* arguments equal) and are equal in the model found. If the literals in     *)
(* fact imply s = t, that is returned. A false equation s = t is handled     *)
(* similarly if it fails in the model. Whether s = t is implied is found by  *)
(* trying to refute s < t and t < s, using just the constraints that hold    *)
(* with equality in the model and are connected with those terms by way of   *)
(* the variables in them; for num and int the result may also be a case      *)
(* split to be explored by the SAT solver.                                   *)
(*                                                                           *)
(* The model is over the reals, though integers are chosen where possible.   *)
(* For num and int two more case splits allow for that. If the sides of a    *)
(* false equation differ by a fraction in the model, one must be less than   *)
(* the other. Failing all else, if a term has a value v in the model that is *)
(* not an integer, it is either at most the integer part of v or greater     *)
(* ("branch and bound"); such splits need not come to an end, so at most     *)
(* smt_max_branches of them are made in a call.                              *)
(*                                                                           *)
(* The functions abs, max and min are also treated as atomic, but with the   *)
(* obvious bounds (e.g. x <= abs x and --x <= abs x) as extra constraints.   *)
(* Only if such a term gets a wrong value in the model is the case split     *)
(* (e.g. abs x = x \/ abs x = --x) returned for the SAT solver to explore.   *)
(* ------------------------------------------------------------------------- *)

let SMT_ARITH (rels,bins,muls,pows,unops) types pushes special =
  let pth_real = prove
   (`(x < y <=> y - x > &0) /\ (x <= y <=> y - x >= &0) /\
     (x > y <=> x - y > &0) /\ (x >= y <=> x - y >= &0) /\
     (x:real = y <=> x - y = &0) /\
     (~(x < y) <=> x - y >= &0) /\ (~(x <= y) <=> x - y > &0) /\
     (~(x > y) <=> y - x >= &0) /\ (~(x >= y) <=> y - x > &0)`,
    REAL_ARITH_TAC)
  and relations = "=" :: rels and binops = bins @ muls
  and tynames = map fst types in
  let is_arith_type ty =
    match ty with Tyapp(s,[]) -> mem s tynames | _ -> false in
  (* An arithmetic literal: negated?, relation, the two sides, type name *)
  let dest_arith tm =
    let neg,atm = if is_neg tm then true,rand tm else false,tm in
    match atm with
      Comb(Comb(Const(r,Tyapp("fun",[Tyapp(ty,[]);_])),s),t)
      when mem r relations && mem ty tynames -> neg,r,s,t,ty
    | _ -> failwith "dest_arith" in
  let rec aliens ins tm acc =
    match tm with
      Comb(Comb(Const(op,_),l),r) when mem op binops ->
        let acc' = aliens ins l (aliens ins r acc) in
        if mem op muls && aliens insert l [] <> [] && aliens insert r [] <> []
        then ins tm acc' else acc'
    | Comb(Const(op,_),x) when mem op unops ->
        if op = "NUMERAL" then acc else aliens ins x acc
    | Comb(Comb(Const(op,_),l),r) when mem op pows && is_numeral r ->
        aliens ins l acc
    | Comb(Comb(Const("DECIMAL",_),_),_) -> acc
    | _ -> ins tm (if is_special tm
                   then itlist (aliens ins) (snd(strip_comb tm)) acc else acc)
  and is_special tm =
    match fst(strip_comb tm) with
      Const(c,_) -> can (assoc c) special
    | _ -> false in
  (* For the solver above: the kind of the special function, if any, at
     the head of an atom, or of the term whose embedding the atom is *)
  let kind tm =
    let tm' = match tm with
                Comb(Const(op,_),t) when mem op unops -> t
              | _ -> tm in
    match fst(strip_comb tm') with
      Const(c,_) -> (try let _,_,k = assoc c special in k with Failure _ -> 0)
    | _ -> 0 in
  let real_conv =
    GEN_REWRITE_CONV I [pth_real] THENC
    GEN_REWRITE_CONV TOP_DEPTH_CONV pushes THENC LAND_CONV SMT_POLY_CONV in
  (* Functions of terms whose results are kept for later calls *)
  let memo f =
    let table = Hashtbl.create 1000 in
    fun tm ->
      try Hashtbl.find table tm with Not_found ->
      let y = f tm in
      if Hashtbl.length table > 20000 then Hashtbl.reset table;
      Hashtbl.add table tm y; y in
  (* From A |- lit to A |- p = &0, p >= &0 or p > &0; fails if the literal
     is not an arithmetic one *)
  let norm_rule th =
    let tm = concl th in
    let neg,r,_,_,ty = dest_arith tm in
    if neg && r = "=" then failwith "norm" else
    EQ_MP ((fst(assoc ty types) THENC real_conv) tm) th in
  let norm = memo (fun tm -> norm_rule(ASSUME tm)) in
  (* The bounds for a term built by one of the special functions, and the
     theorem giving its possible values *)
  let special_bounds = memo (fun tm ->
    let bth,_,_ = assoc (fst(dest_const(fst(strip_comb tm)))) special in
    map (fun th -> PART_MATCH rand th tm) (CONJUNCTS bth))
  and special_cases tm =
    let _,cth,_ = assoc (fst(dest_const(fst(strip_comb tm)))) special in
    PART_MATCH (lhand o lhand) cth tm in
  (* The atoms of a polynomial over the reals *)
  let rec atoms tm acc =
    if is_ratconst tm then acc else
    match tm with
      Comb(Comb(Const(("real_add" | "real_mul" | "real_sub" | "real_div"),_),
                l),r) -> atoms l (atoms r acc)
    | Comb(Comb(Const("real_pow",_),l),_) | Comb(Const("real_neg",_),l) ->
        atoms l acc
    | _ -> insert tm acc in
  (* The pairs (f,x) such that f is applied to x somewhere in tm, where x is
     of an arithmetic type and the function at the head is not arithmetic *)
  let rec apps tm acc =
    match tm with
      Comb(_,_) when not (is_numeral tm) ->
        let free =
          match repeat rator tm with
            Const(c,_) -> not (mem c binops || mem c unops || mem c relations)
          | Var(_,_) -> true
          | _ -> false in
        let rec inside tm acc =
          match tm with
            Comb(f,x) -> inside f (apps x acc)
          | _ -> acc
        and pairs tm acc =
          match tm with
            Comb(f,x) ->
              let acc' = pairs f acc in
              if is_arith_type(type_of x) then insert (f,x) acc' else acc'
          | _ -> acc in
        if free then pairs tm (inside tm acc) else inside tm acc
    | _ -> acc in
  let apps = memo (fun tm -> apps tm []) in
  (* Apply a conversion to both arguments of a binary operator, the second
     one first, where it fails if it would change nothing, and so does this *)
  let binary conv tm =
    let fl,r = dest_comb tm in
    let left() = AP_TERM (rator fl) (conv (rand fl)) in
    match (try Some(conv r) with Failure _ -> None) with
      Some th -> (try MK_COMB(left(),th) with Failure _ -> AP_TERM fl th)
    | None -> AP_THM (left()) r in
  fun rep lits ->
    let arith = mapfilter (fun l -> l,dest_arith l) lits in
    let pos,neqs = partition
     (fun (_,(neg,r,_,_,_)) -> not (neg && r = "=")) arith in
    (* The equalities found by congruence closure are applied by putting
       one term for all the aliens of each class: a constant that they are
       equated with, or else the first of them met. This gives |- tm = tm'
       with that done throughout the literal or arithmetic term tm *)
    let firsts = Hashtbl.create 100 and sums = Hashtbl.create 100 in
    List.iter (fun (_,(_,r,s,t,_)) ->
      if r = "=" then List.iter (fun u ->
        let al = aliens insert u [] in
        if al = [] then Hashtbl.replace firsts (rep u) u
        else if al <> [u] then Hashtbl.replace sums (rep u) u)
       [s;t]) pos;
    let rec reduce tm =
      match tm with
        Comb(Comb(Const(op,_),_),r)
        when mem op binops || mem op relations ||
             mem op pows && is_numeral r ->
          binary reduce tm
      | Comb(Const(op,_) as f,x)
        when op = "~" || mem op unops && op <> "NUMERAL" ->
          AP_TERM f (reduce x)
      | Comb(Const("NUMERAL",_),_) | Comb(Comb(Const("DECIMAL",_),_),_) ->
          fail()
      | _ -> let r = rep tm in
             let a = try Hashtbl.find firsts r
                     with Not_found -> Hashtbl.add firsts r tm; tm in
             if a == tm || a = tm then fail() else ASSUME(mk_eq(tm,a)) in
    (* From A |- lit to A' |- p = &0, p >= &0 or p > &0 after that; the
       polynomial p alone, for a literal; the value of a term in a model *)
    let normal th =
      let th' = try EQ_MP (reduce(concl th)) th with Failure _ -> th in
      PROVE_HYP th' (norm(concl th')) in
    let poly tm =
      lhand(concl(norm(try rand(concl(reduce tm)) with Failure _ -> tm))) in
    let valof value tm =
      let _,(_,zero,_) = assoc (fst(dest_type(type_of tm))) types in
      value(poly(mk_eq(tm,zero))) in
    (* Terms whose equality matters: the sides of false equations, and the
       arguments of functions in the same congruence class (so with any
       earlier arguments equal), one for each class of argument *)
    let neqpairs = map (fun (_,(_,_,s,t,_)) -> s,t) neqs in
    let fresh table key =
      not (Hashtbl.mem table key) && (Hashtbl.add table key (); true) in
    let args =
      let seen = Hashtbl.create 100 in
      itlist (fun lit -> itlist (fun (f,x) acc ->
        let key = rep f,rep x in
        if fresh seen key then (fst key,x)::acc else acc) (apps lit))
       lits [] in
    let als =
      let seen = Hashtbl.create 100 in
      let ins tm acc = if fresh seen tm then tm::acc else acc in
      itlist (fun (s,t) acc -> aliens ins s (aliens ins t acc))
       (map (fun (_,(_,_,s,t,_)) -> s,t) pos @ neqpairs)
       (itlist (fun (_,x) acc -> aliens ins x acc) args []) in
    (* A product is equal to the same thing with each term in it that is
       equated with a sum or product replaced by that, and so on inside it
       (but not for a class within its own replacement): this is how the
       equalities reach nonlinear terms *)
    let rec replace path tm =
      let c = rep tm in
      match (try Some(Hashtbl.find sums c) with Not_found -> None) with
        Some r when r <> tm && not (mem c path) ->
          let th = ASSUME(mk_eq(tm,r)) in
          (try TRANS th (descend (c::path) r) with Failure _ -> th)
      | _ -> descend path tm
    and descend path tm =
      match tm with
        Comb(Comb(Const(op,_),_),_) when mem op binops ->
          binary (replace path) tm
      | Comb(Const(op,_) as f,x) when mem op unops && op <> "NUMERAL" ->
          AP_TERM f (replace path x)
      | _ -> fail() in
    let products =
      if Hashtbl.length sums = 0 then [] else
      mapfilter (normal o descend []) als in
    (* The special functions with their bounds *)
    let specials = map (fun tm -> tm,map normal (special_bounds tm))
                       (filter is_special als) in
    let cs = map (normal o ASSUME o fst) pos @ products @
             flat(map snd specials) in
    (* Those of the special functions that have the wrong value in a model *)
    let wrong specials value =
      mapfilter (fun (tm,_) ->
        let th = special_cases tm in
        if forall (fun eq -> value(poly eq) <>/ num_0) (disjuncts(concl th))
        then th else fail()) specials in
    match smt_linear kind cs with
      Some th,_ -> [th]
    | None,value ->
        let ths = wrong specials value in
        if ths <> [] then ths else
        (* Given that s = t in the model, a refutation of s < t can only use
           constraints p >= &0 with p zero there, since the sum of multiples
           of them that it has to bound s - t is zero there as well. Those
           fall into groups with no atoms in common, of which only the ones
           sharing atoms with s < t matter (at least for the real numbers:
           for the other types this may lose a refutation that relies on
           the values being integers, which the case split still covers) *)
        let groups = lazy (itlist (fun th gs ->
          let a = atoms (lhand(concl th)) [] in
          let yes,no = partition (fun (b,_) -> intersect a b <> []) gs in
          (itlist (union o fst) yes a,th :: flat(map snd yes)) :: no)
         (filter (fun th -> value(lhand(concl th)) =/ num_0) cs) []) in
        let connected th =
          let a = atoms (lhand(concl th)) [] in
          if a = [] then [th] else
          th :: flat(mapfilter (fun (b,ths) ->
            if intersect a b <> [] then ths else fail())
           (Lazy.force groups)) in
        (* Pairs of such arguments with the same value in the model, not
           yet known to be different *)
        let argpairs =
          let table = Hashtbl.create 100 in
          setify (itlist (fun (rf,x) acc ->
            let key = rf,string_of_num(valof value x) in
            let xs = Hashtbl.find_all table key in
            Hashtbl.add table key x;
            itlist (fun x' acc ->
              if mem (mk_neg(mk_eq(x,x'))) lits ||
                 mem (mk_neg(mk_eq(x',x))) lits
              then acc else (if x < x' then x,x' else x',x)::acc) xs acc)
           args []) in
        let ths =
        (* For each such pair that the model makes equal consider s < t
           and t < s. If both are impossible, or the type is discrete (when
           ruling out one sharpens the other), return a trichotomy together
           with whatever was ruled out. But a case that is possible only
           with a wrong value for a special function settles nothing *)
        itlist (fun (s,t) acc ->
          let _,(tri,_,branch) = assoc (fst(dest_type(type_of s))) types in
          let dense = (match branch with None -> true | _ -> false) in
          let d = valof value s -/ valof value t in
          (* The sides differ in the model: but if those of a false equation
             over num or int differ by a fraction, one must be less *)
          if d <>/ num_0 && (dense || is_integer_num d ||
                             not (mem (s,t) neqpairs)) then acc else
          let x,y = dest_eq(lhand(concl tri)) in
          let th = INST [s,x; t,y] tri in
          let lt1,lt2 = dest_disj(rand(concl th)) in
          if mem lt1 lits || mem lt2 lits then acc else
          if d <>/ num_0 then th :: acc else
          let rule lt =
            let ths = connected(normal(ASSUME lt)) in
            match smt_linear kind ths with
              Some th,_ -> [NOT_INTRO(DISCH lt th)],[]
            | None,value' ->
                (* Only the special functions constrained here matter *)
                [],wrong (filter (fun (_,bs) -> intersect bs ths <> [])
                                 specials) value' in
          let ths1,ws1 = rule lt1 and ths2,ws2 = rule lt2 in
          let ths = ths1 @ ths2 in
          if ws1 <> [] || ws2 <> [] then ws1 @ ws2 @ acc
          else if dense && length ths < 2 then acc else
          th :: ths @ acc) (neqpairs @ argpairs) [] in
        if ths <> [] || !smt_branches >= !smt_max_branches then ths else
        (* Otherwise, if some term of type num or int has a value v in the
           model that is not an integer, split on whether it is at most the
           integer part of v ("branch and bound"). Only a term with no such
           term inside it is used, and the candidates are taken in turn,
           starting with those of least absolute value, since which of
           them has a fraction forced on it cannot be seen *)
        let branch a =
          match assoc (fst(dest_type(type_of a))) types with
            _,(_,_,Some b) -> b
          | _ -> fail() in
        let fracs = mapfilter (fun a ->
          ignore(branch a);
          let v = valof value a in
          if is_integer_num v then fail() else a,v) als in
        let fracs = sort (fun (_,v) (_,w) -> abs_num v </ abs_num w)
         (filter (fun (a,_) ->
            not (exists (fun (b,_) -> b <> a && free_in b a) fracs)) fracs) in
        try if fracs = [] then fail() else
            let a,v = el (!smt_branches mod length fracs) fracs in
            let th,mk = branch a in
            let le = lhand(concl th) in
            incr smt_branches;
            [INST [a,lhand le; mk(floor_num v),rand le] th]
        with Failure _ -> [];;

(* ------------------------------------------------------------------------- *)
(* Add a type to those that the solver deals with. Besides the name of the   *)
(* type, this is given:                                                      *)
(*                                                                           *)
(*  - the names of the constants over it that are to be interpreted: the     *)
(*    relations <, <=, > and >=; the binary operations other than            *)
(*    multiplication; multiplication; powers (interpreted when the exponent  *)
(*    is a numeral); and the unary operations, among them the embedding of   *)
(*    the type in the reals and any embeddings of other types in it;         *)
(*                                                                           *)
(*  - a conversion taking a literal over the type (an equation, or one of    *)
(*    those relations or its negation) to an equivalent literal over the     *)
(*    reals, and theorems to be used as rewrite rules on the result, which   *)
(*    push the embedding in the reals through the operations;                *)
(*                                                                           *)
(*  - a theorem |- x = y \/ x < y \/ y < x, the term for zero and, if the    *)
(*    type is discrete, a theorem |- x <= k \/ k < x with a function making  *)
(*    the constant for an integer to put for k;                              *)
(*                                                                           *)
(*  - functions given by cases, such as abs: for each its name, bounds that  *)
(*    always hold, the cases, and whether the value is the least (1) or the  *)
(*    greatest (2) allowed by the bounds.                                    *)
(* ------------------------------------------------------------------------- *)

let extend_smt_arith =
  let syntax = ref ([],[],[],[],[]) and types = ref []
  and pushes = ref [] and specials = ref [] in
  fun name (rels,bins,muls,pows,unops) (conv,push) cases special ->
    let rels0,bins0,muls0,pows0,unops0 = !syntax in
    syntax := (rels0 @ rels,bins0 @ bins,muls0 @ muls,pows0 @ pows,
               unops0 @ unops);
    types := (!types) @ [name,(conv,cases)];
    pushes := (!pushes) @ push;
    specials := (!specials) @ special;
    smt_interpreted := rels @ bins @ muls @ pows @ unops @ (!smt_interpreted);
    smt_theories :=
      filter (fun (s,_) -> s <> "arith") (!smt_theories) @
      ["arith",SMT_ARITH (!syntax) (!types) (!pushes) (!specials)];;

(* ------------------------------------------------------------------------- *)
(* The reals themselves, where the only rewriting needed is to write         *)
(* decimals as fractions.                                                    *)
(* ------------------------------------------------------------------------- *)

extend_smt_arith "real"
 (["real_lt"; "real_le"; "real_gt"; "real_ge"],
  ["real_add"; "real_sub"; "real_div"],["real_mul"],["real_pow"],
  ["real_neg"; "real_of_num"])
 (ALL_CONV,[DECIMAL])
 (REAL_ARITH `x:real = y \/ x < y \/ y < x`,`&0:real`,None)
 ["real_abs",(REAL_ARITH `x:real <= abs x /\ --x <= abs x`,
              REAL_ARITH `abs x:real = x \/ abs x = --x`,1);
  "real_max",(REAL_ARITH `x:real <= max x y /\ y <= max x y`,
              REAL_ARITH `max x y:real = x \/ max x y = y`,1);
  "real_min",(REAL_ARITH `x:real >= min x y /\ y >= min x y`,
              REAL_ARITH `min x y:real = x \/ min x y = y`,2)];;

(* ------------------------------------------------------------------------- *)
(* The natural numbers. Both sides of a literal are normalized before they   *)
(* are embedded in the reals, with SUC x written x + 1 first, so that a      *)
(* product such as SUC x * y is multiplied out. The embedding is then pushed *)
(* through sums and multiplication by numerals, but other products stay      *)
(* inside it, as atoms that the linear solver above knows are not negative.  *)
(* ------------------------------------------------------------------------- *)

let pth = prove
 (`(m < n <=> real_of_num m + &1 <= real_of_num n) /\
   (m <= n <=> real_of_num m <= real_of_num n) /\
   (m > n <=> real_of_num n + &1 <= real_of_num m) /\
   (m >= n <=> real_of_num n <= real_of_num m) /\
   (m = n <=> real_of_num m = real_of_num n) /\
   (~(m < n) <=> real_of_num n <= real_of_num m) /\
   (~(m <= n) <=> real_of_num n + &1 <= real_of_num m) /\
   (~(m > n) <=> real_of_num m <= real_of_num n) /\
   (~(m >= n) <=> real_of_num m + &1 <= real_of_num n)`,
  REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE; REAL_OF_NUM_EQ] THEN
  REWRITE_TAC[GSYM ADD1; LE_SUC_LT; GT; GE; NOT_LT; NOT_LE])
and pth_mul = prove
 (`real_of_num(NUMERAL k * n) = real_of_num(NUMERAL k) * real_of_num n /\
   real_of_num(n * NUMERAL k) = real_of_num n * real_of_num(NUMERAL k)`,
  REWRITE_TAC[REAL_OF_NUM_MUL]) in
let rec suc_conv tm =
  match tm with
    Comb(Const("SUC",_),_) ->
      (RAND_CONV suc_conv THENC GEN_REWRITE_CONV I [ADD1]) tm
  | Comb(Comb(Const(("+" | "*"),_),_),_) -> BINOP_CONV suc_conv tm
  | _ -> REFL tm in
let conv tm =
  ((if is_neg tm then RAND_CONV else I)
     (BINOP_CONV (suc_conv THENC NUM_NORMALIZE_CONV)) THENC
   GEN_REWRITE_CONV I [pth]) tm in
extend_smt_arith "num"
 (["<"; "<="; ">"; ">="],["+"],["*"],[],["SUC"; "NUMERAL"])
 (conv,[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_SUC; pth_mul])
 (prove(`x:num = y \/ x < y \/ y < x`,MESON_TAC[LT_CASES]),`0`,
  Some(prove(`x:num <= k \/ k < x`,REWRITE_TAC[LET_CASES]),mk_numeral))
 ["MAX",(prove(`x <= MAX x y /\ y <= MAX x y`,
               REWRITE_TAC[MAX] THEN MESON_TAC[LE_CASES; LE_REFL]),
         prove(`MAX x y = x \/ MAX x y = y`,
               REWRITE_TAC[MAX] THEN MESON_TAC[]),1);
  "MIN",(prove(`x >= MIN x y /\ y >= MIN x y`,
               REWRITE_TAC[MIN; GE] THEN MESON_TAC[LE_CASES; LE_REFL]),
         prove(`MIN x y = x \/ MIN x y = y`,
               REWRITE_TAC[MIN] THEN MESON_TAC[]),2)];;

smt_commutative := ["real_add"; "real_mul"; "+"; "*"] @ (!smt_commutative);;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the SMT rule to instantiate by matching, about the operations  *)
(* on natural numbers that the solver sees as atomic: these constrain them.  *)
(* ------------------------------------------------------------------------- *)

extend_smt_lemmas
 [prove(`!m n:num. (n <= m ==> (m - n) + n = m) /\ (m <= n ==> m - n = 0)`,
        REWRITE_TAC[SUB_ADD; SUB_EQ_0]);
  prove(`!n. (n = 0 ==> PRE n = 0) /\ (~(n = 0) ==> PRE n + 1 = n)`,
        INDUCT_TAC THEN REWRITE_TAC[PRE; NOT_SUC; ADD1]);
  DIVISION; DIV_ZERO; MOD_ZERO; EVEN_MOD; ODD_MOD];;
