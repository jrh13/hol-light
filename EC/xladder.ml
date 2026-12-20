(* ========================================================================= *)
(* The Montgomery ladder on X coordinates, computing over integers modulo p  *)
(* the X coordinate of a multiple of a point over any field of char p.       *)
(* ========================================================================= *)

needs "EC/xzprojective.ml";;

(* ------------------------------------------------------------------------- *)
(* The ladder step and the ladder for a Montgomery curve C, which in the     *)
(* intended use has integer_mod_ring p as its field, the start values (1,0)  *)
(* being integers. The ladder for n from P = (X,Z) gives a pair of           *)
(* XZ-projective representations of n * P and (n + 1) * P; see the theorem   *)
(* MONTGOMERY_XLADDER below. This is used for x25519 and x448.               *)
(* ------------------------------------------------------------------------- *)

let montgomery_xladderstep = define
 `montgomery_xladderstep C b P (P0,P1) =
        if b then (montgomery_xzdiffadd C P P1 P0,
                   montgomery_xzdouble C P1)
        else (montgomery_xzdouble C P0,
              montgomery_xzdiffadd C P P1 P0)`;;

let montgomery_xladder = define
 `montgomery_xladder (C:int ring#int#int) n P =
    if n = 0 then ((&1,&0),P)
    else montgomery_xladderstep C (n MOD 2 = 1) P
          (montgomery_xladder C (n DIV 2) P)`;;

(* ------------------------------------------------------------------------- *)
(* The pure X coordinate function of the curve with coefficient a modulo p,  *)
(* i.e. the X coordinate of n times a point with X coordinate q (zero for    *)
(* the point at infinity), computed by the ladder over integer_mod_ring p.   *)
(* The "pure" means that n and q are not prenormalized, although q is in     *)
(* effect reduced modulo p.                                                  *)
(* ------------------------------------------------------------------------- *)

let montgomery_purex = define
 `montgomery_purex (p,a) (n,q) =
        if q MOD p = 0 then 0 else
        let (X,Z) =
          FST(montgomery_xladder (integer_mod_ring p,&a,&1) n (&q,&1)) in
        let x = num_of_int(X rem &p)
        and z = num_of_int(Z rem &p) in
        if z = 0 then 0 else
        (x * inverse_mod p z) MOD p`;;

(* ------------------------------------------------------------------------- *)
(* Correctness of the ladder over integers modulo p, giving the result over  *)
(* any field f of characteristic p via the canonical map, as ring_of_int f.  *)
(* ------------------------------------------------------------------------- *)

let MONTGOMERY_XLADDER = prove
 (`!p a (f:A ring) x y n.
        field f /\ ring_char f = p /\ ~(p = 2) /\ ~(p = 3) /\
        montgomery_nonsingular(f,ring_of_num f a,ring_of_num f 1) /\
        SOME(ring_of_num f x,y) IN
        group_carrier (montgomery_group(f,ring_of_num f a,ring_of_num f 1)) /\
        ~(ring_of_num f x = ring_0 f)
        ==> let (X,Z),(X',Z') =
                montgomery_xladder (integer_mod_ring p,&a,&1) n (&x,&1) in
            montgomery_xz f
             (group_pow (montgomery_group(f,ring_of_num f a,ring_of_num f 1))
                        (SOME(ring_of_num f x,y)) n)
             (ring_of_int f X,ring_of_int f Z) /\
            montgomery_xz f
             (group_pow (montgomery_group(f,ring_of_num f a,ring_of_num f 1))
                        (SOME(ring_of_num f x,y)) (n+1))
             (ring_of_int f X',ring_of_int f Z')`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_of_num f a:A`; `ring_of_num f 1:A`]
    MONTGOMERY_GROUP) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[montgomery_xladder] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[group_pow; GROUP_POW_1; ADD_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC let_CONV THEN REWRITE_TAC[montgomery_xz] THEN
    REWRITE_TAC[RING_OF_INT] THEN
    REWRITE_TAC[GSYM RING_OF_INT_CLAUSES] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_DIV_1; RING_OF_INT] THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM];
    FIRST_X_ASSUM(MP_TAC o SPEC `n DIV 2`)] THEN
  ASM_REWRITE_TAC[ARITH_RULE `n DIV 2 < n <=> ~(n = 0)`] THEN
  ABBREV_TAC
   `P = montgomery_xladder (integer_mod_ring p,&a,&1) (n DIV 2) (&x,&1)` THEN
  POP_ASSUM MP_TAC THEN
  SPEC_TAC(`P:(int#int)#(int#int)`,`P:(int#int)#(int#int)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`Xn:int`; `Zn:int`; `Xm:int`; `Zm:int`] THEN
  DISCH_THEN SUBST1_TAC THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV let_CONV)) THEN
  ABBREV_TAC `m = n DIV 2` THEN
  ABBREV_TAC `b = n MOD 2` THEN
  SUBGOAL_THEN `n = 2 * m + b` SUBST_ALL_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "b"] THEN ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `montgomery_xz (f:A ring)
                  (SOME (ring_of_num f x,y)) (ring_of_num f x,ring_1 f)`
  ASSUME_TAC THENL
   [REWRITE_TAC[montgomery_xz] THEN
    ASM_SIMP_TAC[RING_DIV_1; RING_OF_NUM; RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o MATCH_MP (ARITH_RULE
   `n MOD 2 = b ==> b = 1 \/ b = 0`)) THEN
  REWRITE_TAC[ARITH_EQ; montgomery_xladderstep] THEN
  LET_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `ring_of_num f a:A`; `ring_of_num f 1:A`;
                   `SOME(ring_of_num f x,y):(A#A)option`; `m:num`;
                   `(ring_of_num f x:A,ring_1 f)`;
                   `ring_of_int f Xm:A,ring_of_int f Zm`;
                   `ring_of_int f Xn:A,ring_of_int f Zn`]
        MONTGOMERY_XZDIFFADD_GROUP);
    MP_TAC(ISPECL [`f:A ring`; `ring_of_num f a:A`; `ring_of_num f 1:A`;
                   `SOME(ring_of_num f x,y):(A#A)option`; `m + 1`;
                   `ring_of_int f Xm:A,ring_of_int f Zm`]
        MONTGOMERY_XZDOUBLE_GROUP) THEN
    REWRITE_TAC[ARITH_RULE `2 * (m + 1) = (2 * m + 1) + 1`];
    MP_TAC(ISPECL [`f:A ring`; `ring_of_num f a:A`; `ring_of_num f 1:A`;
                   `SOME(ring_of_num f x,y):(A#A)option`; `m:num`;
                   `ring_of_int f Xn:A,ring_of_int f Zn`]
        MONTGOMERY_XZDOUBLE_GROUP) THEN
    REWRITE_TAC[ADD_CLAUSES];
    MP_TAC(ISPECL [`f:A ring`; `ring_of_num f a:A`; `ring_of_num f 1:A`;
                   `SOME(ring_of_num f x,y):(A#A)option`; `m:num`;
                   `(ring_of_num f x:A,ring_1 f)`;
                   `ring_of_int f Xm:A,ring_of_int f Zm`;
                   `ring_of_int f Xn:A,ring_of_int f Zn`]
        MONTGOMERY_XZDIFFADD_GROUP) THEN
    REWRITE_TAC[ADD_CLAUSES]] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_OF_NUM; FIELD_NONTRIVIAL] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PAIR_EQ]) THEN
  REWRITE_TAC[montgomery_xzdiffadd; montgomery_xzdouble] THEN
  REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[RING_OF_INT_CLAUSES; GSYM RING_OF_INT_OF_NUM] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; RING_OF_INT_EQ] THEN
  ASM_REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Recovery of the affine X coordinate, and the X coordinate function.       *)
(* ------------------------------------------------------------------------- *)

let MONTGOMERY_PUREX_BOUND = prove
 (`!p a n q. ~(p = 0) ==> montgomery_purex (p,a) (n,q) < p`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[montgomery_purex] THEN
  LET_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_REWRITE_TAC[MOD_LT_EQ_LT] THEN ASM_ARITH_TAC);;

let MONTGOMERY_PUREX = prove
 (`!p a (f:A ring) n q Q.
        prime p /\ ~(p = 2) /\ ~(p = 3) /\
        field f /\ ring_char f = p /\
        montgomery_nonsingular(f,ring_of_num f a,ring_of_num f 1) /\
        Q IN
        group_carrier(montgomery_group(f,ring_of_num f a,ring_of_num f 1)) /\
        montgomery_xmap f Q = ring_of_num f q
        ==> montgomery_xmap f
             (group_pow (montgomery_group(f,ring_of_num f a,ring_of_num f 1))
                        Q n) =
            ring_of_num f (montgomery_purex (p,a) (n,q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_of_num f a:A`; `ring_of_num f 1:A`]
    MONTGOMERY_GROUP) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  UNDISCH_TAC `montgomery_xmap f Q = ring_of_num (f:A ring) q` THEN
  UNDISCH_TAC `Q IN group_carrier
   (montgomery_group(f,ring_of_num f a,ring_of_num (f:A ring) 1))` THEN
  SPEC_TAC(`Q:(A#A)option`,`Q:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPEC
     `montgomery_group(f,ring_of_num f a,ring_of_num (f:A ring) 1)`
     (GEN_ALL GROUP_POW_ID)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[montgomery_xmap] THEN DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_OF_NUM_EQ_0; DIVIDES_MOD; RING_OF_NUM_0;
                 montgomery_purex];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  REWRITE_TAC[montgomery_xmap] THEN DISCH_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  ASM_CASES_TAC `ring_of_num f q:A = ring_0 f` THENL
   [SUBGOAL_THEN `y:A = ring_0 f` ASSUME_TAC THENL
     [UNDISCH_TAC
       `SOME(ring_of_num f q:A,y) IN
        group_carrier(montgomery_group(f,ring_of_num f a,ring_of_num f 1))`
      THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SET_RULE
       `(x:(A#A)option) IN montgomery_curve(C:A ring#A#A) <=>
        montgomery_curve C x`] THEN
      REWRITE_TAC[montgomery_curve] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
        (fun th -> not(concl th = `field(f:A ring)`)))) THEN
      FIELD_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_of_num f a:A`; `ring_of_num f 1:A`;
                   `NONE:(A#A)option`; `n:num`]
        GROUP_POW_MONTGOMERY_TORSION) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_OF_NUM_EQ_0] o
      check (fun th -> concl th = `ring_of_num f q = ring_0 (f:A ring)`)) THEN
    ASM_SIMP_TAC[DIVIDES_MOD; montgomery_purex; RING_OF_NUM_0] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[montgomery_xmap];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [RING_OF_NUM_EQ_0] o
    check (fun th -> concl th = `~(ring_of_num f q = ring_0 (f:A ring))`)) THEN
  ASM_SIMP_TAC[DIVIDES_MOD; montgomery_purex; RING_OF_NUM_0] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `a:num`; `f:A ring`; `q:num`; `y:A`; `n:num`]
        MONTGOMERY_XLADDER) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_MOD; RING_OF_NUM_0] THEN
  ABBREV_TAC
   `P = montgomery_xladder (integer_mod_ring p,&a,&1) n (&q,&1)` THEN
  POP_ASSUM MP_TAC THEN
  SPEC_TAC(`P:(int#int)#(int#int)`,`P:(int#int)#(int#int)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`Xn:int`; `Zn:int`; `Xm:int`; `Zm:int`] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SPEC_TAC(`group_pow (montgomery_group(f,ring_of_num f a,ring_of_num f 1))
                      (SOME (ring_of_num f q,y:A)) n`,
           `Q:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[montgomery_xz; montgomery_xmap] THEN
  SUBGOAL_THEN
   `&(num_of_int(Xn rem &p)) = Xn rem &p /\
    &(num_of_int(Zn rem &p)) = Zn rem &p`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    ASM_SIMP_TAC[INT_REM_POS_EQ; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[RING_OF_INT_EQ_0; GSYM INT_REM_EQ_0; RING_OF_NUM_0] THEN
  GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPEC `f:A ring` RING_OF_NUM_MOD) THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[ring_div; RING_OF_NUM_MUL] THEN
  ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
  MP_TAC(ISPEC `f:A ring` RING_OF_INT_REM) THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(K ALL_TAC) THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_LINV_UNIQUE THEN
  REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; RING_OF_INT] THEN
  ASM_REWRITE_TAC[RING_OF_INT_CLAUSES; RING_OF_INT_EQ] THEN
  MATCH_MP_TAC INT_CONG_TRANS THEN
  EXISTS_TAC
   `&(inverse_mod p (num_of_int (Zn rem &p))) *
    &(num_of_int (Zn rem &p)):int` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INT_CONG_LMUL THEN
    ASM_REWRITE_TAC[INT_CONG_RREM; INT_CONG_REFL];
    REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_congruent] THEN
    REWRITE_TAC[INVERSE_MOD_LMUL_EQ]] THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
  ASM_REWRITE_TAC[num_divides; GSYM INT_REM_EQ_0; INT_REM_REM]);;
