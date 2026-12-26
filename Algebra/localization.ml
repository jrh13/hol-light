(* ========================================================================= *)
(* Localization of modules at a multiplicative system (Atiyah-Macdonald,     *)
(* Introduction to Commutative Algebra).                                     *)
(*                                                                           *)
(*   module_localequiv r s M (x,a) (y,b)  <=> (u b) x = (u a) y for some u   *)
(*                                            in s; the class of (x,a) is    *)
(*                                            the fraction x/a               *)
(*   module_localization r s M            the module S^-1 M of the fractions *)
(*                                        over ring_localization r s         *)
(*   module_fractionate r s M             the map x |-> x/1                  *)
(*   module_localization_map r s (M,N) u  the map S^-1 u, x/a |-> (u x)/a    *)
(*                                                                           *)
(* Here s is a multiplicative system of the ring r (ring_multsys r s) and    *)
(* the ring of fractions is that of Library/ringtheory.ml, whose elements    *)
(* are the classes ring_localequiv r s (c,t). The localization at a prime    *)
(* ideal p is the one at s = ring_carrier r DIFF p.                          *)
(*                                                                           *)
(* Main results: the universal property (MODULE_LOCALIZATION_UNIVERSAL);     *)
(* S^-1 M is the base change of M along r -> S^-1 r; localization is exact   *)
(* (MODULE_LOCALIZATION_MAP_EXACTNESS), commutes with products, quotients    *)
(* and tensor products, and keeps bases, finite generation and the           *)
(* Noetherian property; S^-1 r is flat over r; and the local-global          *)
(* principles: that an element or a module is zero, that a homomorphism is   *)
(* injective or surjective, that a pair of homomorphisms is exact and that a *)
(* module is flat can be tested at the maximal ideals, or at all primes      *)
(* (MODULE_EXACTNESS_LOCALIZATIONS, FLAT_MODULE_LOCALIZATIONS).              *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/tensor.ml";;
needs "Algebra/flat.ml";;

(* ------------------------------------------------------------------------- *)
(* The equivalence on pairs (x,a), x in M and a in s, whose classes are the  *)
(* fractions x/a: (x,a) ~ (y,b) <=> (u b) x = (u a) y for some u in s. It is *)
(* compatible with the operations on fractions: -(x/a) = (-x)/a,             *)
(* x/a + y/b = (b x + a y)/(a b) and (c/t) (x/a) = (c x)/(t a).              *)
(* ------------------------------------------------------------------------- *)

let module_localequiv = new_definition
 `module_localequiv (r:A ring) s (M:B group#(A->B->B)) (x,a) (y,b) <=>
        x IN group_carrier(FST M) /\ y IN group_carrier(FST M) /\
        a IN s /\ b IN s /\
        ?u. u IN s /\ SND M (ring_mul r u b) x = SND M (ring_mul r u a) y`;;

let MODULE_LOCALEQUIV_REFL = prove
 (`!r s (M:B group#(A->B->B)) x a.
        module_localequiv r s M (x,a) (x,a) <=>
        x IN group_carrier(FST M) /\ a IN s`,
  REWRITE_TAC[module_localequiv] THEN MESON_TAC[]);;

let MODULE_LOCALEQUIV_SYM = prove
 (`!r s (M:B group#(A->B->B)) x a y b.
        module_localequiv r s M (x,a) (y,b) <=>
        module_localequiv r s M (y,b) (x,a)`,
  REWRITE_TAC[module_localequiv] THEN MESON_TAC[]);;

let MODULE_LOCALEQUIV_TRANS = prove
 (`!r s (M:B group#(A->B->B)) x a y b z c.
        ring_multsys r s /\ module r M /\
        module_localequiv r s M (x,a) (y,b) /\
        module_localequiv r s M (y,b) (z,c)
        ==> module_localequiv r s M (x,a) (z,c)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; module_localequiv] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`;
    `x:B`; `a:A`; `y:B`; `b:A`; `z:B`; `c:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `u:A` THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `v:A` THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_mul r (ring_mul r u v) (b:A)` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier r /\ v IN ring_carrier r /\
    a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `(e:A->B->B) (ring_mul r u a)` o
    check (free_in `v:A` o concl) o check (is_eq o concl)) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `(e:A->B->B) (ring_mul r v c)` o
    check (free_in `u:A` o concl) o check (is_eq o concl)) THEN
  MODULE_NORM_TAC[]);;

(* Two pairs are equivalent exactly when their classes are equal: with this  *)
(* an equation between fractions becomes a statement about representatives.  *)
let MODULE_LOCALEQUIV_EQUIV = prove
 (`!r s (M:B group#(A->B->B)) x a y b.
        ring_multsys r s /\ module r M /\
        y IN group_carrier(FST M) /\ b IN s
        ==> (module_localequiv r s M (x,a) (y,b) <=>
             module_localequiv r s M (x,a) = module_localequiv r s M (y,b))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  EQ_TAC THENL
   [ASM_MESON_TAC[MODULE_LOCALEQUIV_SYM; MODULE_LOCALEQUIV_TRANS];
    DISCH_THEN(MP_TAC o SPECL [`y:B`; `b:A`]) THEN
    ASM_MESON_TAC[MODULE_LOCALEQUIV_REFL]]);;

(* In particular the fractions x/a and y/b are equal when b x = a y.         *)
let MODULE_LOCALEQUIV_EQ_CROSS = prove
 (`!r s (M:B group#(A->B->B)) x a y b.
        ring_multsys r s /\ module r M /\
        x IN group_carrier(FST M) /\ a IN s /\
        y IN group_carrier(FST M) /\ b IN s /\
        SND M b x = SND M a y
        ==> module_localequiv r s M (x,a) = module_localequiv r s M (y,b)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV] THEN
  REWRITE_TAC[module_localequiv] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_1 r:A` THEN
  ASM_SIMP_TAC[RING_MULTSYS; RING_MUL_LID]);;

let MODULE_LOCALEQUIV_NEG = prove
 (`!r s (M:B group#(A->B->B)) x a y b.
        ring_multsys r s /\ module r M /\
        module_localequiv r s M (x,a) (y,b)
        ==> module_localequiv r s M (group_inv (FST M) x,a)
                                    (group_inv (FST M) y,b)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; module_localequiv] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`;
    `x:B`; `a:A`; `y:B`; `b:A`] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `u:A` THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_INV] THEN EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN MODULE_NORM_TAC[]);;

let MODULE_LOCALEQUIV_ADD = prove
 (`!r s (M:B group#(A->B->B)) x a x' a' y b y' b'.
        ring_multsys r s /\ module r M /\
        module_localequiv r s M (x,a) (x',a') /\
        module_localequiv r s M (y,b) (y',b')
        ==> module_localequiv r s M
             (group_mul (FST M) (SND M b x) (SND M a y),ring_mul r a b)
             (group_mul (FST M) (SND M b' x') (SND M a' y'),ring_mul r a' b')`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; module_localequiv] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`;
    `x:B`; `a:A`; `x':B`; `a':A`; `y:B`; `b:A`; `y':B`; `b':A`] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `u:A` THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `v:A` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier r /\ v IN ring_carrier r /\
    a IN ring_carrier r /\ b IN ring_carrier r /\
    a' IN ring_carrier r /\ b' IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul r a b IN s /\ ring_mul r a' (b':A) IN s`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GROUP_MUL; MATCH_MP MODULE_SMUL th]) THEN
  EXISTS_TAC `ring_mul r u (v:A)` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    AP_TERM `(e:A->B->B) (ring_mul r u (ring_mul r a' a))` o
    check (free_in `v:A` o concl) o check (is_eq o concl)) THEN
  FIRST_X_ASSUM(MP_TAC o
    AP_TERM `(e:A->B->B) (ring_mul r v (ring_mul r b' b))` o
    check (free_in `u:A` o concl) o check (is_eq o concl)) THEN
  MODULE_NORM_TAC[]);;

let MODULE_LOCALEQUIV_SMUL = prove
 (`!r s (M:B group#(A->B->B)) c t c' t' x a x' a'.
        ring_multsys r s /\ module r M /\
        ring_localequiv r s (c,t) (c',t') /\
        module_localequiv r s M (x,a) (x',a')
        ==> module_localequiv r s M (SND M c x,ring_mul r t a)
                                    (SND M c' x',ring_mul r t' a')`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; module_localequiv;
              ring_localequiv] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`;
    `c:A`; `t:A`; `c':A`; `t':A`; `x:B`; `a:A`; `x':B`; `a':A`] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `u:A` THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `v:A` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier r /\ v IN ring_carrier r /\
    t IN ring_carrier r /\ t' IN ring_carrier r /\
    a IN ring_carrier r /\ a' IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_mul r u c) t' = ring_mul r (ring_mul r u c') (t:A)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (free_in `ring_sub (r:A ring)` o concl)) THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul r t a IN s /\ ring_mul r t' (a':A) IN s`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]) THEN
  EXISTS_TAC `ring_mul r u (v:A)` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    AP_TERM `(e:A->B->B) (ring_mul r u (ring_mul r t' c))` o
    check (free_in `v:A` o concl) o check (is_eq o concl)) THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `(e:A->B->B) (ring_mul r v a) x'` o
    AP_TERM `e:A->B->B` o
    check (free_in `c':A` o concl) o check (is_eq o concl)) THEN
  MODULE_NORM_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A function f of two arguments has the form f x y = h (g1 x) (g2 y) on the *)
(* pairs that satisfy P exactly when f x y depends only on g1 x and g2 y     *)
(* there: the companion of FUNCTION_FACTORS_LEFT_GEN for functions of two    *)
(* arguments. With these two lemmas the compatibility results above give the *)
(* operations on fractions as functions on the classes (in the proof of      *)
(* MODULE_LOCALIZATION).                                                     *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_FACTORS_LEFT_GEN_2 = prove
 (`!P (f:A->B->C) (g1:A->D) (g2:B->E).
        (!x x' y y'. P x y /\ P x' y' /\ g1 x = g1 x' /\ g2 y = g2 y'
                     ==> f x y = f x' y') <=>
        (?h. !x y. P x y ==> f x y = h (g1 x) (g2 y))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\(x:A,y:B). (P:A->B->bool) x y`;
                 `\(x:A,y:B). (f:A->B->C) x y`;
                 `\(x:A,y:B). ((g1:A->D) x,(g2:B->E) y)`]
                FUNCTION_FACTORS_LEFT_GEN) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [EXISTS_CURRY] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* MODULE_LOCALEQUIV_EQ_TAC is the tactic of this file for equations between *)
(* fractions. With ring_multsys r s and module r M among the assumptions (it *)
(* fails at once when there is no assumption of one of the two kinds), it    *)
(* turns an equation between classes of module_localequiv r s M into the     *)
(* equivalence of the representatives and proves that by the witness 1 in    *)
(* the definition and normalization in the module; it also proves the        *)
(* membership conditions that arise. The ring and the multiplicative system  *)
(* are those of an assumption ring_multsys r s, whatever their names and     *)
(* types, and the witness is the element ring_1 r of s that this assumption  *)
(* gives.                                                                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_LOCALEQUIV_EQ_TAC =
  let ASSUME_EACH_TAC rule =
    ASSUM_LIST(fun asl ->
      match mapfilter rule asl with
        [] -> failwith "MODULE_LOCALEQUIV_EQ_TAC"
      | ths -> MAP_EVERY ASSUME_TAC ths) in
  ASSUME_EACH_TAC(MATCH_MP MODULE_SMUL_GEN) THEN
  ASSUME_EACH_TAC(REWRITE_RULE[SUBSET] o MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  MODULE_PLAIN_DEEP_ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV; GROUP_INV;
                                 GROUP_MUL; GROUP_ID; RING_MULTSYS; RING_MUL;
                                 RING_1; RING_ADD] THEN
  REWRITE_TAC[module_localequiv] THEN
  MODULE_PLAIN_DEEP_ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_ID; RING_MULTSYS;
                                 RING_MUL; RING_1; RING_ADD] THEN
  REPEAT(CONJ_TAC ORELSE GEN_TAC ORELSE DISCH_TAC) THEN
  FIRST
   [FIRST_ASSUM(fun th ->
      let th1 = MATCH_MP RING_1_IN_MULTSYS th in
      EXISTS_TAC(lhand(concl th1)) THEN
      CONJ_TAC THENL [ACCEPT_TAC th1; MODULE_NORM_TAC[]]);
    ASM_SMT_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; RING_MULTSYS]];;

(* ------------------------------------------------------------------------- *)
(* The group of fractions and the module S^-1 M over ring_localization r s.  *)
(* The operations are picked by the choice operator among the functions on   *)
(* the classes that act on the representatives as MODULE_LOCALIZATION says,  *)
(* so they are specified only for a multiplicative system s and a module M.  *)
(* ------------------------------------------------------------------------- *)

let module_localization = new_definition
 `module_localization (r:A ring) s (M:B group#(A->B->B)) =
        group({module_localequiv r s M (x,a) |x,a|
                 x IN group_carrier(FST M) /\ a IN s},
              module_localequiv r s M (group_id(FST M),ring_1 r),
              (@f. !x a. x IN group_carrier(FST M) /\ a IN s
                         ==> f (module_localequiv r s M (x,a)) =
                             module_localequiv r s M
                              (group_inv (FST M) x,a)),
              (@f. !x a y b. x IN group_carrier(FST M) /\ a IN s /\
                             y IN group_carrier(FST M) /\ b IN s
                             ==> f (module_localequiv r s M (x,a))
                                   (module_localequiv r s M (y,b)) =
                                 module_localequiv r s M
                                  (group_mul (FST M) (SND M b x) (SND M a y),
                                   ring_mul r a b))),
        (@f. !c t x a. c IN ring_carrier r /\ t IN s /\
                       x IN group_carrier(FST M) /\ a IN s
                       ==> f (ring_localequiv r s (c,t))
                             (module_localequiv r s M (x,a)) =
                           module_localequiv r s M
                            (SND M c x,ring_mul r t a))`;;

let MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M
        ==> group_carrier(FST(module_localization r s M)) =
              {module_localequiv r s M (x,a) |x,a|
                 x IN group_carrier(FST M) /\ a IN s} /\
            group_id(FST(module_localization r s M)) =
              module_localequiv r s M (group_id(FST M),ring_1 r) /\
            (!x a. x IN group_carrier(FST M) /\ a IN s
                   ==> group_inv (FST(module_localization r s M))
                         (module_localequiv r s M (x,a)) =
                       module_localequiv r s M (group_inv (FST M) x,a)) /\
            (!x a y b. x IN group_carrier(FST M) /\ a IN s /\
                       y IN group_carrier(FST M) /\ b IN s
                       ==> group_mul (FST(module_localization r s M))
                             (module_localequiv r s M (x,a))
                             (module_localequiv r s M (y,b)) =
                           module_localequiv r s M
                            (group_mul (FST M) (SND M b x) (SND M a y),
                             ring_mul r a b)) /\
            (!c t x a. c IN ring_carrier r /\ t IN s /\
                       x IN group_carrier(FST M) /\ a IN s
                       ==> SND(module_localization r s M)
                             (ring_localequiv r s (c,t))
                             (module_localequiv r s M (x,a)) =
                           module_localequiv r s M
                            (SND M c x,ring_mul r t a))`,
  let localequiv_imp_eq = prove
   (`!r s (M:B group#(A->B->B)) p q.
          ring_multsys r s /\ module r M /\ module_localequiv r s M p q
          ==> module_localequiv r s M p = module_localequiv r s M q`,
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_localequiv]) THEN
    ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV]) in
  let localization_operations_exist = prove
   (`!r s (M:B group#(A->B->B)).
          ring_multsys r s /\ module r M
          ==> (?f. !x a. x IN group_carrier(FST M) /\ a IN s
                         ==> f (module_localequiv r s M (x,a)) =
                             module_localequiv r s M
                              (group_inv (FST M) x,a)) /\
              (?f. !x a y b. x IN group_carrier(FST M) /\ a IN s /\
                             y IN group_carrier(FST M) /\ b IN s
                             ==> f (module_localequiv r s M (x,a))
                                   (module_localequiv r s M (y,b)) =
                                 module_localequiv r s M
                                  (group_mul (FST M) (SND M b x) (SND M a y),
                                   ring_mul r a b)) /\
              (?f. !c t x a. c IN ring_carrier r /\ t IN s /\
                             x IN group_carrier(FST M) /\ a IN s
                             ==> f (ring_localequiv r s (c,t))
                                   (module_localequiv r s M (x,a)) =
                                 module_localequiv r s M
                                  (SND M c x,ring_mul r t a))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
    GEN_REWRITE_TAC BINDER_CONV [FORALL_UNPAIR_THM] THEN
    TRY(GEN_REWRITE_TAC (BINDER_CONV o BINDER_CONV) [FORALL_UNPAIR_THM]) THEN
    GEN_REWRITE_TAC ONCE_DEPTH_CONV [EQ_SYM_EQ] THEN
    REWRITE_TAC[GSYM FUNCTION_FACTORS_LEFT_GEN;
                GSYM FUNCTION_FACTORS_LEFT_GEN_2; FORALL_PAIR_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC localequiv_imp_eq THEN
    ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC MODULE_LOCALEQUIV_NEG;
      MATCH_MP_TAC MODULE_LOCALEQUIV_ADD;
      MATCH_MP_TAC MODULE_LOCALEQUIV_SMUL] THEN
    ASM_SIMP_TAC[MODULE_LOCALEQUIV_EQUIV; RING_LOCALEQUIV_EQUIV]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                localization_operations_exist) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (ASSUME_TAC o SELECT_RULE)) THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(lhand(rand(snd(strip_forall(concl module_localization))))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM(REWRITE_CONV[module_localization]
   `FST(module_localization r s (M:B group#(A->B->B)))`)] THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[RIGHT_FORALL_IMP_THM; IMP_CONJ]) THEN
    REWRITE_TAC[RIGHT_FORALL_IMP_THM; IMP_CONJ; FORALL_IN_GSPEC] THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
      MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
    REPEAT(CONJ_TAC ORELSE GEN_TAC ORELSE DISCH_TAC) THEN
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_ID;
                                   RING_MULTSYS; RING_MUL; RING_1] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MODULE_LOCALEQUIV_EQ_TAC;
    REWRITE_TAC(map (fun th -> BETA_RULE
       (ISPEC `FST(module_localization r s (M:B group#(A->B->B)))`
              (GEN_REWRITE_RULE I [FUN_EQ_THM] th)))
      [group_carrier; group_id; group_inv; group_mul]) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[module_localization]]);;

let MODULE_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M
        ==> module (ring_localization r s) (module_localization r s M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[module_def] THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER; abelian_group] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM; IMP_CONJ; FORALL_IN_GSPEC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  REPEAT(CONJ_TAC ORELSE GEN_TAC ORELSE DISCH_TAC) THEN
  MODULE_PLAIN_DEEP_ASM_SIMP_TAC
   [GROUP_INV; GROUP_MUL; GROUP_ID; RING_MULTSYS; RING_MUL; RING_1; RING_ADD;
    RING_LOCALIZATION_ADD; RING_LOCALIZATION_MUL; RING_LOCALIZATION_1] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MODULE_LOCALEQUIV_EQ_TAC);;

(* ------------------------------------------------------------------------- *)
(* The map x |-> x/1, which is r-linear into S^-1 M with its scalars         *)
(* restricted along ring_fractionate r s; the elements x/a = (1/a) (x/1),    *)
(* and when x/a is zero or, more generally, lies in the extension of a       *)
(* submodule n of M, the set of the fractions y/b with y in n: when t x is   *)
(* in n for some t in s (MODULE_LOCALEQUIV_IN_EXTENSION). If some element of *)
(* s kills M then S^-1 M is zero, and conversely when M is finitely          *)
(* generated. If x is in the span of b then x/a is in the span of the        *)
(* fractions y/1 with y in b (MODULE_LOCALEQUIV_IN_SPAN); so S^-1 M is       *)
(* finitely generated when M is.                                             *)
(* ------------------------------------------------------------------------- *)

let module_fractionate = new_definition
 `module_fractionate (r:A ring) s (M:B group#(A->B->B)) =
        \x. module_localequiv r s M (x,ring_1 r)`;;

let MODULE_LOCALEQUIV_IN_CARRIER = prove
 (`!r s (M:B group#(A->B->B)) x a.
        ring_multsys r s /\ module r M /\
        x IN group_carrier(FST M) /\ a IN s
        ==> module_localequiv r s M (x,a) IN
            group_carrier(FST(module_localization r s M))`,
  SIMP_TAC[MODULE_LOCALIZATION; IN_ELIM_THM] THEN MESON_TAC[]);;

let MODULE_FRACTIONATE_IN_CARRIER = prove
 (`!r s (M:B group#(A->B->B)) x.
        ring_multsys r s /\ module r M /\ x IN group_carrier(FST M)
        ==> module_fractionate r s M x IN
            group_carrier(FST(module_localization r s M))`,
  SIMP_TAC[module_fractionate; MODULE_LOCALEQUIV_IN_CARRIER; RING_MULTSYS]);;

let MODULE_LOCALIZATION_ELEMENT = prove
 (`!r s (M:B group#(A->B->B)) w.
        ring_multsys r s /\ module r M
        ==> (w IN group_carrier(FST(module_localization r s M)) <=>
             ?x a. x IN group_carrier(FST M) /\ a IN s /\
                   w = module_localequiv r s M (x,a))`,
  SIMP_TAC[MODULE_LOCALIZATION; IN_ELIM_THM] THEN MESON_TAC[]);;

let MODULE_LOCALEQUIV_SPLIT = prove
 (`!r s (M:B group#(A->B->B)) x a.
        ring_multsys r s /\ module r M /\
        x IN group_carrier(FST M) /\ a IN s
        ==> module_localequiv r s M (x,a) =
            SND(module_localization r s M) (ring_localequiv r s (ring_1 r,a))
               (module_fractionate r s M x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[module_fractionate; MODULE_LOCALIZATION; RING_1;
               RING_MULTSYS] THEN
  MODULE_LOCALEQUIV_EQ_TAC);;

let MODULE_LOCALEQUIV_EQ_0 = prove
 (`!r s (M:B group#(A->B->B)) x a.
        ring_multsys r s /\ module r M /\
        x IN group_carrier(FST M) /\ a IN s
        ==> (module_localequiv r s M (x,a) =
             group_id(FST(module_localization r s M)) <=>
             ?t. t IN s /\ SND M t x = group_id(FST M))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION] THEN
  ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV; GROUP_ID; RING_MULTSYS] THEN
  REWRITE_TAC[module_localequiv] THEN
  ASM_SIMP_TAC[GROUP_ID; RING_MULTSYS] THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN MODULE_NORM_TAC[]);;

let MODULE_FRACTIONATE_EQ_0 = prove
 (`!r s (M:B group#(A->B->B)) x.
        ring_multsys r s /\ module r M /\ x IN group_carrier(FST M)
        ==> (module_fractionate r s M x =
             group_id(FST(module_localization r s M)) <=>
             ?t. t IN s /\ SND M t x = group_id(FST M))`,
  SIMP_TAC[module_fractionate; MODULE_LOCALEQUIV_EQ_0; RING_MULTSYS]);;

let MODULE_FRACTIONATE_ID = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M
        ==> module_fractionate r s M (group_id(FST M)) =
            group_id(FST(module_localization r s M))`,
  SIMP_TAC[module_fractionate; MODULE_LOCALIZATION]);;

let MODULE_LOCALEQUIV_IN_EXTENSION = prove
 (`!r s (M:B group#(A->B->B)) n y b.
        ring_multsys r s /\ module r M /\ submodule r M n /\
        y IN group_carrier(FST M) /\ b IN s
        ==> (module_localequiv r s M (y,b) IN
             {module_localequiv r s M (x,a) | x,a | x IN n /\ a IN s} <=>
             ?t. t IN s /\ SND M t y IN n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [submodule]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))) THEN
    SUBGOAL_THEN `x IN group_carrier(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV] THEN
    ASM_REWRITE_TAC[module_localequiv] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul r u a:A` THEN ASM_MESON_TAC[RING_MULTSYS];
    DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`SND (M:B group#(A->B->B)) t y`; `ring_mul r t b:A`] THEN
    ASM_SIMP_TAC[RING_MULTSYS] THEN MODULE_LOCALEQUIV_EQ_TAC]);;

let MODULE_HOMOMORPHISM_FRACTIONATE = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M
        ==> module_homomorphism r
             (M,restrict_scalars (ring_fractionate r s)
                                 (module_localization r s M))
             (module_fractionate r s M)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[restrict_scalars; module_homomorphism; GROUP_HOMOMORPHISM;
              SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER] THEN
  ASM_SIMP_TAC[module_fractionate; ring_fractionate; MODULE_LOCALIZATION;
               RING_1; RING_MULTSYS; GROUP_MUL] THEN
  REPEAT STRIP_TAC THEN MODULE_LOCALEQUIV_EQ_TAC);;

let TRIVIAL_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)) a.
        ring_multsys r s /\ module r M /\ a IN s /\
        a IN module_annihilator r M
        ==> trivial_group(FST(module_localization r s M))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING] THEN
  X_GEN_TAC `w:B#A->bool` THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `b:A`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_LOCALEQUIV_EQ_0] THEN EXISTS_TAC `a:A` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(a:A) IN module_annihilator r (M:B group#(A->B->B))` THEN
  REWRITE_TAC[module_annihilator; IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

let TRIVIAL_GROUP_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M /\ trivial_group(FST M)
        ==> trivial_group(FST(module_localization r s M))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TRIVIAL_MODULE_LOCALIZATION THEN
  EXISTS_TAC `ring_1 r:A` THEN
  ASM_SIMP_TAC[RING_MULTSYS; module_annihilator; IN_ELIM_THM; RING_1] THEN
  ASM_MESON_TAC[trivial_group; IN_SING; MODULE_1_SMUL_GEN]);;

let TRIVIAL_MODULE_LOCALIZATION_EQ = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M /\ finitely_generated_module r M
        ==> (trivial_group(FST(module_localization r s M)) <=>
             ?a. a IN s /\ a IN module_annihilator r M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[TRIVIAL_MODULE_LOCALIZATION]] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC o
    REWRITE_RULE[finitely_generated_module]) THEN
  SUBGOAL_THEN `(s:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_multsys]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN g ==> ?t. t IN s /\ (e:A->B->B) t x = group_id G`
  MP_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`; `x:B`]
      MODULE_FRACTIONATE_EQ_0) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `trivial_group(FST(module_localization r s (G:B group,e:A->B->B)))` THEN
    REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC MODULE_FRACTIONATE_IN_CARRIER THEN ASM_REWRITE_TAC[FST];
    DISCH_THEN(X_CHOOSE_TAC `t:B->A` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  EXISTS_TAC `ring_product r g (t:B->A)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[]
     (ISPECL [`r:A ring`; `\x:A. x IN s`] RING_PRODUCT_CLOSED)) THEN
    ASM_MESON_TAC[RING_1_IN_MULTSYS; RING_MUL_IN_MULTSYS];
    ALL_TAC] THEN
  REWRITE_TAC[module_annihilator; FST; SND; IN_ELIM_THM; RING_PRODUCT] THEN
  SUBGOAL_THEN
   `module_span r (G,e) g SUBSET
    {x | x IN group_carrier G /\
         (e:A->B->B) (ring_product r g t) x IN {group_id G}}`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_SMUL_PREIMAGE THEN
      ASM_SIMP_TAC[RING_PRODUCT; SUBMODULE_TRIVIAL];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `g:B->bool`;
                   `t:B->A`; `x:B`; `x:B`] MODULE_RING_PRODUCT_SMUL_EQ_ID) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM SET_TAC[];
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

let MODULE_LOCALEQUIV_IN_SPAN = prove
 (`!r s (M:B group#(A->B->B)) b x a.
        ring_multsys r s /\ module r M /\ b SUBSET group_carrier(FST M) /\
        x IN module_span r M b /\ a IN s
        ==> module_localequiv r s M (x,a) IN
            module_span (ring_localization r s) (module_localization r s M)
                        (IMAGE (module_fractionate r s M) b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x IN group_carrier(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_SPAN_SUBSET_GEN; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_LOCALEQUIV_SPLIT] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP; RIGHT_IMP_FORALL_THM]
    IN_SUBMODULE_SMUL) THEN
  EXISTS_TAC `ring_localization r (s:A->bool)` THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN; MODULE_MODULE_LOCALIZATION;
               RING_LOCALEQUIV_IN_CARRIER; RING_1] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_localization r (s:A->bool)`;
    `ring_fractionate r (s:A->bool)`;
    `module_localization r s (M:B group#(A->B->B))`;
    `IMAGE (module_fractionate r s (M:B group#(A->B->B))) b`]
   MODULE_SPAN_RESTRICT_SCALARS_SUBSET) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE] THEN
  MATCH_MP_TAC(SET_RULE `(x:C) IN t ==> t SUBSET u ==> x IN u`) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`;
    `restrict_scalars (ring_fractionate r s)
      (module_localization r s (M:B group#(A->B->B)))`;
    `module_fractionate r s (M:B group#(A->B->B))`; `b:B->bool`]
   MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FRACTIONATE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]);;

let FINITELY_GENERATED_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M /\ finitely_generated_module r M
        ==> finitely_generated_module (ring_localization r s)
              (module_localization r s M)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `IMAGE (module_fractionate r s (M:B group#(A->B->B))) g` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[MODULE_FRACTIONATE_IN_CARRIER; SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[MODULE_SPAN_SUBSET_GEN] THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION; SUBSET; FORALL_IN_GSPEC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_LOCALEQUIV_IN_SPAN THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The annihilator of the fraction x/1 in S^-1 M consists of the fractions   *)
(* a/b with a in the annihilator of x.                                       *)
(* ------------------------------------------------------------------------- *)

let MODULE_ELEMENT_ANNIHILATOR_FRACTIONATE = prove
 (`!r s (M:B group#(A->B->B)) x.
        ring_multsys r s /\ module r M /\ x IN group_carrier(FST M)
        ==> module_element_annihilator (ring_localization r s)
              (module_localization r s M) (module_fractionate r s M x) =
            {ring_localequiv r s (a,b) | a,b |
             a IN module_element_annihilator r M x /\ b IN s}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
    MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  MATCH_MP_TAC(SET_RULE
   `!u. s SUBSET u /\ t SUBSET u /\ (!z:Z. z IN u ==> (z IN s <=> z IN t))
        ==> s = t`) THEN
  EXISTS_TAC `ring_carrier(ring_localization r (s:A->bool))` THEN
  REWRITE_TAC[MODULE_ELEMENT_ANNIHILATOR_SUBSET] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_MODULE_ELEMENT_ANNIHILATOR] THEN
    ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER; FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `t:A`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IN_MODULE_ELEMENT_ANNIHILATOR; RING_LOCALEQUIV_IN_CARRIER;
               RING_LOCALEQUIV_IN_LOCALIZATION_IDEAL;
               RING_IDEAL_MODULE_ELEMENT_ANNIHILATOR; module_fractionate;
               RING_1_IN_MULTSYS; MODULE_LOCALEQUIV_EQ_0;
               ISPEC `r:A ring` MODULE_SMUL_GEN; RING_MUL_IN_MULTSYS] THEN
  ASM_MESON_TAC[MODULE_MUL_SMUL_GEN; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* For M = ring_module r the construction is the ring of fractions of        *)
(* Library/ringtheory.ml: the two equivalences on pairs are equal, so are    *)
(* the maps x |-> x/1, and S^-1 r as a module over ring_localization r s is  *)
(* that ring as a module over itself.                                        *)
(* ------------------------------------------------------------------------- *)

let MODULE_LOCALEQUIV_RING_MODULE = prove
 (`!(r:A ring) s.
        ring_multsys r s
        ==> module_localequiv r s (ring_module r) = ring_localequiv r s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `a:A`; `y:A`; `b:A`] THEN
  REWRITE_TAC[module_localequiv; ring_localequiv; ring_module; FST; SND;
              RING_ADDITIVE_GROUP] THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(y:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(a:A) IN s` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(b:A) IN s` THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `(u:A) IN s` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier r /\ b IN ring_carrier r /\ u IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `u:A`; `a:A`; `b:A`; `x:A`; `y:A`]
   (RING_RULE
     `!r u a b x y:A.
          u IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
          x IN ring_carrier r /\ y IN ring_carrier r
          ==> (ring_mul r (ring_mul r u b) x =
               ring_mul r (ring_mul r u a) y <=>
               ring_mul r u (ring_sub r (ring_mul r x b) (ring_mul r y a)) =
               ring_0 r)`)) THEN
  ASM_REWRITE_TAC[]);;

let MODULE_FRACTIONATE_RING_MODULE = prove
 (`!(r:A ring) s.
        ring_multsys r s
        ==> module_fractionate r s (ring_module r) = ring_fractionate r s`,
  SIMP_TAC[module_fractionate; ring_fractionate;
           MODULE_LOCALEQUIV_RING_MODULE]);;

let MODULE_LOCALIZATION_RING_MODULE = prove
 (`!(r:A ring) s.
        ring_multsys r s
        ==> module_localization r s (ring_module r) =
            ring_module (ring_localization r s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_localization] THEN
  ASM_SIMP_TAC[MODULE_LOCALEQUIV_RING_MODULE] THEN
  REWRITE_TAC[ring_module; FST; SND; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[ring_additive_group] THEN ASM_SIMP_TAC[RING_LOCALIZATION] THEN
  REWRITE_TAC[PAIR_EQ] THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  AP_TERM_TAC THEN ABS_TAC THEN REPEAT(AP_TERM_TAC THEN ABS_TAC) THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p ==> q <=> p ==> r)`) THEN
  STRIP_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r /\ b IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  ASM_MESON_TAC[RING_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The universal property: an r-linear map f from M into an S^-1 r-module P, *)
(* viewed as an r-module by restriction along ring_fractionate r s, extends  *)
(* to an S^-1 r-linear map from S^-1 M, by x/a |-> (1/a) (f x), and any two  *)
(* such extensions agree on S^-1 M (MODULE_LOCALIZATION_UNIVERSAL); for two  *)
(* S^-1 r-linear maps out of S^-1 M that agree on the fractions x/1 are      *)
(* equal on S^-1 M (MODULE_HOMOMORPHISMS_EQ_FROM_MODULE_LOCALIZATION).       *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISMS_EQ_FROM_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)) (P:C group#((A#A->bool)->C->C)) g g'.
        ring_multsys r s /\ module r M /\
        module_homomorphism (ring_localization r s)
          (module_localization r s M,P) g /\
        module_homomorphism (ring_localization r s)
          (module_localization r s M,P) g' /\
        (!x. x IN group_carrier(FST M)
             ==> g(module_fractionate r s M x) =
                 g'(module_fractionate r s M x))
        ==> !w. w IN group_carrier(FST(module_localization r s M))
                ==> g w = g' w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`w:B#A->bool`; `x:B`; `a:A`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_LOCALEQUIV_SPLIT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism]) THEN
  ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER; RING_LOCALEQUIV_IN_CARRIER;
               RING_MULTSYS; RING_1]);;

let MODULE_LOCALIZATION_UNIVERSAL = prove
 (`!r s (M:B group#(A->B->B)) (P:C group#((A#A->bool)->C->C)) f.
        ring_multsys r s /\ module r M /\
        module (ring_localization r s) P /\
        module_homomorphism r (M,restrict_scalars (ring_fractionate r s) P) f
        ==> ?g. module_homomorphism (ring_localization r s)
                  (module_localization r s M,P) g /\
                (!x. x IN group_carrier(FST M)
                     ==> g(module_fractionate r s M x) = f x) /\
                (!g'. module_homomorphism (ring_localization r s)
                        (module_localization r s M,P) g' /\
                      (!x. x IN group_carrier(FST M)
                           ==> g'(module_fractionate r s M x) = f x)
                      ==> !w. w IN
                              group_carrier(FST(module_localization r s M))
                              ==> g' w = g w)`,
  let fraction_eq_tac =
    REWRITE_TAC[ring_fractionate] THEN
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC
     [RING_LOCALIZATION_MUL; RING_LOCALIZATION_ADD; RING_LOCALIZATION_1;
      RING_MUL; RING_ADD; RING_1; RING_MULTSYS] THEN
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC[GSYM RING_LOCALEQUIV_EQUIV; RING_MUL;
                                   RING_ADD; RING_1; RING_MULTSYS] THEN
    REWRITE_TAC[ring_localequiv] THEN
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC
     [RING_MUL; RING_ADD; RING_1; RING_MULTSYS] THEN
    EXISTS_TAC `ring_1 r:A` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_1_IN_MULTSYS]; ALL_TAC] THEN
    RING_TAC THEN ASM_SIMP_TAC[] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[restrict_scalars; module_homomorphism;
                 GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; FST; SND] o
    check (free_in `f:B->C` o concl)) THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
                   `FST(P:C group#((A#A->bool)->C->C))`;
                   `SND(P:C group#((A#A->bool)->C->C))`] th))
   [MODULE_SMUL; MODULE_SMUL_MUL; MODULE_MUL_SMUL; MODULE_1_SMUL] THEN
  ASM_REWRITE_TAC[PAIR] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\p:B#A. FST p IN group_carrier(FST(M:B group#(A->B->B))) /\
             SND p IN s`;
    `\p:B#A. SND (P:C group#((A#A->bool)->C->C))
               (ring_localequiv r s (ring_1 r,SND p)) ((f:B->C) (FST p))`;
    `module_localequiv r s (M:B group#(A->B->B))`]
   FUNCTION_FACTORS_LEFT_GEN) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `a:A`; `y:B`; `b:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV] THEN
    REWRITE_TAC[module_localequiv] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `f:B->C` o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `SND (P:C group#((A#A->bool)->C->C))
          (ring_localequiv r s (ring_1 r,ring_mul r (ring_mul r u a) b))`) THEN
    SUBGOAL_THEN
     `ring_localequiv (r:A ring) s (ring_1 r,a) =
      ring_mul (ring_localization r s)
       (ring_localequiv r s (ring_1 r,ring_mul r (ring_mul r u a) b))
       (ring_fractionate r s (ring_mul r u b)) /\
      ring_localequiv r s (ring_1 r,b) =
      ring_mul (ring_localization r s)
       (ring_localequiv r s (ring_1 r,ring_mul r (ring_mul r u a) b))
       (ring_fractionate r s (ring_mul r u a))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN CONV_TAC SYM_CONV THEN fraction_eq_tac; ALL_TAC] THEN
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER;
                                   RING_FRACTIONATE_IN_CARRIER; RING_MUL;
                                   RING_1; RING_MULTSYS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:(B#A->bool)->C` o GSYM) THEN
  EXISTS_TAC `g:(B#A->bool)->C` THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    STRIP_TAC THEN X_GEN_TAC `g':(B#A->bool)->C` THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_MODULE_LOCALIZATION THEN
    EXISTS_TAC `P:C group#((A#A->bool)->C->C)` THEN ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] MODULE_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM; IMP_CONJ; FORALL_IN_GSPEC] THEN
  REPEAT(CONJ_TAC ORELSE GEN_TAC ORELSE DISCH_TAC) THEN
  MODULE_PLAIN_DEEP_ASM_SIMP_TAC[module_fractionate;
                                 RING_LOCALEQUIV_IN_CARRIER; RING_MULTSYS;
                                 RING_1; RING_MUL; GROUP_MUL] THENL
   [SUBGOAL_THEN
     `ring_localequiv (r:A ring) s (ring_1 r,a) =
      ring_mul (ring_localization r s)
       (ring_localequiv r s (ring_1 r,ring_mul r a a'))
       (ring_fractionate r s a') /\
      ring_localequiv r s (ring_1 r,a') =
      ring_mul (ring_localization r s)
       (ring_localequiv r s (ring_1 r,ring_mul r a a'))
       (ring_fractionate r s a)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN CONV_TAC SYM_CONV THEN fraction_eq_tac;
      MODULE_PLAIN_DEEP_ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER;
                                     RING_FRACTIONATE_IN_CARRIER; RING_MUL;
                                     RING_1; RING_MULTSYS]];
    SUBGOAL_THEN
     `ring_mul (ring_localization r s)
       (ring_localequiv r s (ring_1 r,ring_mul r b a'))
       (ring_fractionate r s a) =
      ring_mul (ring_localization (r:A ring) s)
       (ring_localequiv r s (a,b)) (ring_localequiv r s (ring_1 r,a'))`
    MP_TAC THENL [fraction_eq_tac; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `(f:B->C) x` o
      AP_TERM `SND (P:C group#((A#A->bool)->C->C))`) THEN
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER;
                                   RING_FRACTIONATE_IN_CARRIER; RING_MUL;
                                   RING_1; RING_MULTSYS];
    ASM_SIMP_TAC[GSYM RING_LOCALIZATION_1]]);;

(* ------------------------------------------------------------------------- *)
(* S^-1 M is the base change of M along r -> S^-1 r, by c (x) x |-> c (x/1), *)
(* so that 1 (x) x |-> x/1.                                                  *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_BASE_CHANGE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M
        ==> ?k. module_isomorphism (ring_localization r s)
                 (base_change_module (r,ring_localization r s)
                    (ring_fractionate r s) M,
                  module_localization r s M) k /\
                !c x. c IN ring_carrier(ring_localization r s) /\
                      x IN group_carrier(FST M)
                      ==> k(pure_tensor r
                             (algebra_module (r,ring_localization r s)
                                             (ring_fractionate r s),M) c x) =
                          SND(module_localization r s M) c
                             (module_fractionate r s M x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_localization r (s:A->bool)`;
    `ring_fractionate r (s:A->bool)`; `M:B group#(A->B->B)`;
    `module_localization r s (M:B group#(A->B->B))`;
    `module_fractionate r s (M:B group#(A->B->B))`]
   (MODULE_VAR_RULE BASE_CHANGE_LIFT)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
    `base_change_module (r,ring_localization r s) (ring_fractionate r s)
                        (M:B group#(A->B->B))`;
    `pure_tensor r
      (algebra_module (r,ring_localization r s) (ring_fractionate r s),
       M:B group#(A->B->B)) (ring_1(ring_localization r s))`]
   MODULE_LOCALIZATION_UNIVERSAL) THEN
  ASM_SIMP_TAC[GSYM restrict_scalars; ETA_AX; MODULE_MODULE_LOCALIZATION;
               MODULE_BASE_CHANGE_MODULE; MODULE_HOMOMORPHISM_FRACTIONATE;
               MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT] THEN
  DISCH_THEN(X_CHOOSE_THEN `bwd:(B#A->bool)->(((A#A->bool)#B->A)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  DISCH_THEN(fun th ->
    EXISTS_TAC(rand(concl(CONJUNCT1 th))) THEN STRIP_ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_ISOMORPHISMS_IMP_ISOMORPHISM THEN
  EXISTS_TAC `bwd:(B#A->bool)->(((A#A->bool)#B->A)->bool)` THEN
  ASM_REWRITE_TAC[module_isomorphisms] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(MODULE_VAR_RULE
      MODULE_HOMOMORPHISMS_EQ_FROM_BASE_CHANGE_MODULE) THEN
    EXISTS_TAC
     `base_change_module (r,ring_localization r s) (ring_fractionate r s)
                         (M:B group#(A->B->B))`;
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_MODULE_LOCALIZATION THEN
    EXISTS_TAC `module_localization r s (M:B group#(A->B->B))`] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; RING_1; MODULE_1_SMUL_GEN;
               MODULE_FRACTIONATE_IN_CARRIER; MODULE_MODULE_LOCALIZATION] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] MODULE_HOMOMORPHISM_COMPOSE_ALT)) THEN
  ASM_REWRITE_TAC[ETA_AX]);;

let MODULE_ISOMORPHISM_BASE_CHANGE_LOCALIZATION_UNIT = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M
        ==> ?k. module_isomorphism (ring_localization r s)
                 (base_change_module (r,ring_localization r s)
                    (ring_fractionate r s) M,
                  module_localization r s M) k /\
                !x. x IN group_carrier(FST M)
                    ==> k(pure_tensor r
                           (algebra_module (r,ring_localization r s)
                                           (ring_fractionate r s),M)
                           (ring_1(ring_localization r s)) x) =
                        module_fractionate r s M x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
    MODULE_ISOMORPHISM_BASE_CHANGE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_1; MODULE_1_SMUL_GEN; MODULE_MODULE_LOCALIZATION;
               MODULE_FRACTIONATE_IN_CARRIER]);;

let ISOMORPHIC_LOCALIZATION_BASE_CHANGE = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M
        ==> isomorphic_module (ring_localization r s)
             (module_localization r s M,
              base_change_module (r,ring_localization r s)
                                 (ring_fractionate r s) M)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
  REWRITE_TAC[isomorphic_module] THEN
  ASM_MESON_TAC[MODULE_ISOMORPHISM_BASE_CHANGE_LOCALIZATION]);;

(* ------------------------------------------------------------------------- *)
(* Localization of free modules. If b is a basis of M, the fractions x/1 for *)
(* x in b form a basis of S^-1 M over S^-1 r, and when 0 is not in s the map *)
(* x |-> x/1 is injective on b; so the localization of a finite free module  *)
(* is finite free. The proofs transport the basis 1 (x) b of the base change *)
(* along S^-1 r (x)_r M ~= S^-1 M.                                           *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)) b.
        ring_multsys r s /\ module r M /\ module_basis r M b
        ==> module_basis (ring_localization r s) (module_localization r s M)
             (IMAGE (module_fractionate r s M) b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
    MODULE_ISOMORPHISM_BASE_CHANGE_LOCALIZATION_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(((A#A->bool)#B->A)->bool)->(B#A->bool)`
   (CONJUNCTS_THEN2 (LABEL_TAC "iso") ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_localization r (s:A->bool)`;
                 `ring_fractionate r (s:A->bool)`; `M:B group#(A->B->B)`;
                 `b:B->bool`] MODULE_BASIS_BASE_CHANGE_MODULE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE] THEN
  DISCH_THEN(fun th -> REMOVE_THEN "iso" (fun iso -> MP_TAC(MATCH_MP
   (REWRITE_RULE[TAUT `p /\ q /\ r ==> s <=> q /\ r ==> p ==> s`]
     MODULE_BASIS_ISOMORPHIC_IMAGE_GEN) (CONJ iso (CONJUNCT1 th))))) THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; RING_HOMOMORPHISM_FRACTIONATE] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC IMAGE_EQ THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (MODULE_VAR_RULE MODULE_BASIS_IMP_SUBSET)) THEN
  ASM_SIMP_TAC[SUBSET; o_THM]);;

let MODULE_FRACTIONATE_INJECTIVE_ON_BASIS = prove
 (`!r s (M:B group#(A->B->B)) b.
        ring_multsys r s /\ ~(ring_0 r IN s) /\
        module r M /\ module_basis r M b
        ==> !x y. x IN b /\ y IN b /\
                  module_fractionate r s M x = module_fractionate r s M y
                  ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
    MODULE_ISOMORPHISM_BASE_CHANGE_LOCALIZATION_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(((A#A->bool)#B->A)->bool)->(B#A->bool)`
    STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (MODULE_VAR_RULE MODULE_BASIS_IMP_SUBSET)) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_localization r (s:A->bool)`;
                 `ring_fractionate r (s:A->bool)`; `M:B group#(A->B->B)`;
                 `b:B->bool`] MODULE_BASIS_BASE_CHANGE_MODULE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE; TRIVIAL_RING_LOCALIZATION] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP (MODULE_VAR_RULE MODULE_BASIS_IMP_SUBSET))
   (LABEL_TAC "inj")) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  REMOVE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[]);;

let FINITE_FREE_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M /\ finite_free_module r M
        ==> finite_free_module (ring_localization r s)
                               (module_localization r s M)`,
  REWRITE_TAC[finite_free_module] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (module_fractionate r s (M:B group#(A->B->B))) b` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; MODULE_BASIS_MODULE_LOCALIZATION]);;

(* ------------------------------------------------------------------------- *)
(* Functoriality: u : M -> N induces S^-1 u : S^-1 M -> S^-1 N, with         *)
(* x/a |-> (u x)/a, so x/1 |-> (u x)/1; the identity induces the identity,   *)
(* and a composite the composite of the induced maps.                        *)
(* ------------------------------------------------------------------------- *)

let module_localization_map = new_definition
 `module_localization_map (r:A ring) s
                          (M:B group#(A->B->B),N:C group#(A->C->C)) (u:B->C) =
        RESTRICTION (group_carrier(FST(module_localization r s M)))
         (@g. module_homomorphism (ring_localization r s)
                (module_localization r s M,module_localization r s N) g /\
              !x. x IN group_carrier(FST M)
                  ==> g(module_fractionate r s M x) =
                      module_fractionate r s N (u x))`;;

let MODULE_LOCALIZATION_MAP = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        ring_multsys r s /\ module r M /\ module r N /\
        module_homomorphism r (M,N) u
        ==> module_homomorphism (ring_localization r s)
             (module_localization r s M,module_localization r s N)
             (module_localization_map r s (M,N) u) /\
            (!x a. x IN group_carrier(FST M) /\ a IN s
                   ==> module_localization_map r s (M,N) u
                         (module_localequiv r s M (x,a)) =
                       module_localequiv r s N (u x,a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
    `module_localization r s (N:C group#(A->C->C))`;
    `module_fractionate r s (N:C group#(A->C->C)) o (u:B->C)`]
   MODULE_LOCALIZATION_UNIVERSAL) THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION; o_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `N:C group#(A->C->C)` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FRACTIONATE];
    DISCH_THEN(STRIP_ASSUME_TAC o SELECT_RULE o MATCH_MP (MESON[]
     `(?g:A->B. P1 g /\ P2 g /\ P3 g) ==> (?g. P1 g /\ P2 g)`))] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[module_localization_map] THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RESTRICTION; MODULE_MODULE_LOCALIZATION];
    DISCH_THEN(ASSUME_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [module_homomorphism]) THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MODULE_LOCALEQUIV_SPLIT; MODULE_FRACTIONATE_IN_CARRIER;
                 RING_LOCALEQUIV_IN_CARRIER; RING_1] THEN
    AP_TERM_TAC THEN REWRITE_TAC[module_localization_map] THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; MODULE_FRACTIONATE_IN_CARRIER]]);;

(* The induced map as a function on the carrier: it sends x/a to (u x)/a.    *)
let MODULE_LOCALIZATION_MAP_ALT = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        ring_multsys r s /\ module r M /\ module r N /\
        module_homomorphism r (M,N) u
        ==> module_localization_map r s (M,N) u =
            RESTRICTION (group_carrier(FST(module_localization r s M)))
             (@g. !x a. x IN group_carrier(FST M) /\ a IN s
                        ==> g(module_localequiv r s M (x,a)) =
                            module_localequiv r s N (u x,a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `u:B->C`] MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `?g. !x a. x IN group_carrier(FST M) /\ a IN s
              ==> g(module_localequiv r s (M:B group#(A->B->B)) (x,a)) =
                  module_localequiv r s (N:C group#(A->C->C)) (u x,a)`
  (ASSUME_TAC o SELECT_RULE) THENL
   [EXISTS_TAC
     `module_localization_map r s
       (M:B group#(A->B->B),N:C group#(A->C->C)) u` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC
   `group_carrier(FST(module_localization r s (M:B group#(A->B->B))))` THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; module_localization_map];
    ASM_SIMP_TAC[RESTRICTION; MODULE_LOCALIZATION_ELEMENT] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let MODULE_LOCALIZATION_MAP_FRACTIONATE = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) u x.
        ring_multsys r s /\ module r M /\ module r N /\
        module_homomorphism r (M,N) u /\ x IN group_carrier(FST M)
        ==> module_localization_map r s (M,N) u (module_fractionate r s M x) =
            module_fractionate r s N (u x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_fractionate] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `u:B->C`] MODULE_LOCALIZATION_MAP) THEN
  ASM_SIMP_TAC[RING_MULTSYS]);;

let MODULE_LOCALIZATION_MAP_ID = prove
 (`!r s (M:B group#(A->B->B)) w.
        ring_multsys r s /\ module r M /\
        w IN group_carrier(FST(module_localization r s M))
        ==> module_localization_map r s (M,M) (\x. x) w = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `M:B group#(A->B->B)`; `\x:B. x`]
    MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in `w:B#A->bool` o concl)) THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

let MODULE_LOCALIZATION_MAP_COMPOSE = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
     u v w.
        ring_multsys r s /\ module r M /\ module r N /\ module r P /\
        module_homomorphism r (M,N) u /\ module_homomorphism r (N,P) v /\
        w IN group_carrier(FST(module_localization r s M))
        ==> module_localization_map r s (N,P) v
              (module_localization_map r s (M,N) u w) =
            module_localization_map r s (M,P) (v o u) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r (M:B group#(A->B->B),P:D group#(A->D->D))
                         ((v:C->D) o (u:B->C))`
  ASSUME_TAC THENL [ASM_MESON_TAC[MODULE_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `u:B->C`] MODULE_LOCALIZATION_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:C group#(A->C->C)`;
                 `P:D group#(A->D->D)`; `v:C->D`] MODULE_LOCALIZATION_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `P:D group#(A->D->D)`; `(v:C->D) o (u:B->C)`]
    MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(ASSUME_TAC o CONJUNCT2)) THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in `w:B#A->bool` o concl)) THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:B->C) x IN group_carrier(FST(N:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Exactness: the image and the kernel of S^-1 u are the extensions of the   *)
(* image and the kernel of u (GROUP_IMAGE_MODULE_LOCALIZATION_MAP,           *)
(* GROUP_KERNEL_MODULE_LOCALIZATION_MAP). So localization preserves          *)
(* injections, surjections, exactness, short exact sequences and             *)
(* isomorphisms.                                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_IMAGE_MODULE_LOCALIZATION_MAP = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        ring_multsys r s /\ module r M /\ module r N /\
        module_homomorphism r (M,N) u
        ==> group_image
             (FST(module_localization r s M),FST(module_localization r s N))
             (module_localization_map r s (M,N) u) =
            {module_localequiv r s N (y,a) | y,a |
             y IN group_image (FST M,FST N) u /\ a IN s}`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[group_image; MODULE_LOCALIZATION] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `u:B->C`] MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

let GROUP_KERNEL_MODULE_LOCALIZATION_MAP = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        ring_multsys r s /\ module r M /\ module r N /\
        module_homomorphism r (M,N) u
        ==> group_kernel
             (FST(module_localization r s M),FST(module_localization r s N))
             (module_localization_map r s (M,N) u) =
            {module_localequiv r s M (x,a) | x,a |
             x IN group_kernel (FST M,FST N) u /\ a IN s}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `u:B->C`] MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  SUBGOAL_THEN
   `!x a. x IN group_carrier(FST M) /\ a IN s
          ==> (module_localequiv r s (M:B group#(A->B->B)) (x,a) IN
               {module_localequiv r s M (x,a) | x,a |
                x IN group_kernel (FST M,FST(N:C group#(A->C->C))) (u:B->C) /\
                a IN s} <=>
               module_localequiv r s N (u x,a) =
               group_id(FST(module_localization r s N)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MODULE_LOCALEQUIV_EQ_0; MODULE_LOCALEQUIV_IN_EXTENSION;
                 SUBMODULE_GROUP_KERNEL_GEN] THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism]) THEN
    ASM_MESON_TAC[MODULE_SMUL_GEN; RING_MULTSYS];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [group_kernel] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `w:B#A->bool` THEN
  GEN_REWRITE_TAC LAND_CONV [IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `w IN group_carrier(FST(module_localization r s (M:B group#(A->B->B))))`
  THENL
   [POP_ASSUM MP_TAC THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MODULE_LOCALEQUIV_IN_CARRIER];
    ASM_REWRITE_TAC[IN_ELIM_THM; group_kernel] THEN
    ASM_MESON_TAC[MODULE_LOCALEQUIV_IN_CARRIER]]);;

let MODULE_MONOMORPHISM_MODULE_LOCALIZATION_MAP = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        ring_multsys r s /\ module r M /\ module r N /\
        module_monomorphism r (M,N) u
        ==> module_monomorphism (ring_localization r s)
             (module_localization r s M,module_localization r s N)
             (module_localization_map r s (M,N) u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM]) THEN
  ASM_SIMP_TAC[MODULE_MONOMORPHISM; MODULE_LOCALIZATION_MAP;
               GROUP_KERNEL_MODULE_LOCALIZATION_MAP] THEN
  MATCH_MP_TAC(SET_RULE
   `z IN s /\ (!x:Z. x IN s ==> x = z) ==> s = {z}`) THEN
  ASM_SIMP_TAC[FORALL_IN_GSPEC; IN_SING; IMP_CONJ; FORALL_UNWIND_THM2;
               MODULE_LOCALEQUIV_EQ_0; GROUP_ID] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; MODULE_LOCALIZATION] THEN
  ASM_MESON_TAC[MODULE_SMUL_ID_GEN; RING_MULTSYS]);;

let MODULE_EPIMORPHISM_MODULE_LOCALIZATION_MAP = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        ring_multsys r s /\ module r M /\ module_epimorphism r (M,N) u
        ==> module_epimorphism (ring_localization r s)
             (module_localization r s M,module_localization r s N)
             (module_localization_map r s (M,N) u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module r (N:C group#(A->C->C))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM]) THEN
  ASM_SIMP_TAC[MODULE_EPIMORPHISM; MODULE_LOCALIZATION_MAP;
               GROUP_IMAGE_MODULE_LOCALIZATION_MAP; MODULE_LOCALIZATION]);;

let MODULE_LOCALIZATION_MAP_EXACTNESS = prove
 (`!r s (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     u v.
        ring_multsys r s /\ module r M1 /\ module r M2 /\ module r M3 /\
        module_exactness r (M1,M2,M3) (u,v)
        ==> module_exactness (ring_localization r s)
             (module_localization r s M1,module_localization r s M2,
              module_localization r s M3)
             (module_localization_map r s (M1,M2) u,
              module_localization_map r s (M2,M3) v)`,
  REWRITE_TAC[module_exactness] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_MAP; GROUP_IMAGE_MODULE_LOCALIZATION_MAP;
               GROUP_KERNEL_MODULE_LOCALIZATION_MAP]);;

let SHORT_EXACT_MODULE_SEQUENCE_LOCALIZATION = prove
 (`!r s (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     u v.
        ring_multsys r s /\ module r M1 /\ module r M2 /\
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> short_exact_module_sequence (ring_localization r s)
             (module_localization r s M1,module_localization r s M2,
              module_localization r s M3)
             (module_localization_map r s (M1,M2) u,
              module_localization_map r s (M2,M3) v)`,
  REWRITE_TAC[short_exact_module_sequence] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `module r (M3:D group#(A->D->D))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_MONOMORPHISM_MODULE_LOCALIZATION_MAP;
               MODULE_EPIMORPHISM_MODULE_LOCALIZATION_MAP;
               MODULE_LOCALIZATION_MAP_EXACTNESS]);;

let MODULE_ISOMORPHISM_MODULE_LOCALIZATION_MAP = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        ring_multsys r s /\ module r M /\ module_isomorphism r (M,N) u
        ==> module_isomorphism (ring_localization r s)
             (module_localization r s M,module_localization r s N)
             (module_localization_map r s (M,N) u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module r (N:C group#(A->C->C))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE; MODULE_ISOMORPHISM_IMP_EPIMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `u:B->C`]
    MODULE_MONOMORPHISM_MODULE_LOCALIZATION_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `u:B->C`]
    MODULE_EPIMORPHISM_MODULE_LOCALIZATION_MAP) THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_MONOMORPHISM;
               MODULE_ISOMORPHISM_IMP_EPIMORPHISM;
               MODULE_ISOMORPHISM_GROUP_ISOMORPHISM;
               MODULE_MODULE_LOCALIZATION] THEN
  REWRITE_TAC[module_monomorphism; module_epimorphism;
              GSYM GROUP_MONOMORPHISM_EPIMORPHISM] THEN
  SIMP_TAC[]);;

let ISOMORPHIC_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        ring_multsys r s /\ module r M /\ isomorphic_module r (M,N)
        ==> isomorphic_module (ring_localization r s)
             (module_localization r s M,module_localization r s N)`,
  REWRITE_TAC[isomorphic_module] THEN
  MESON_TAC[MODULE_ISOMORPHISM_MODULE_LOCALIZATION_MAP]);;

(* ------------------------------------------------------------------------- *)
(* Localization commutes with binary products: S^-1(M x N) ~= S^-1 M x       *)
(* S^-1 N, by w |-> (S^-1 FST w,S^-1 SND w), so (x,y)/a |-> (x/a,y/a).       *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_LOCALIZATION_PROD_MODULE = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        ring_multsys r s /\ module r M /\ module r N
        ==> module_isomorphism (ring_localization r s)
             (module_localization r s (prod_module M N),
              prod_module (module_localization r s M)
                          (module_localization r s N))
             (\w. module_localization_map r s (prod_module M N,M) FST w,
                  module_localization_map r s (prod_module M N,N) SND w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
                MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS) THEN
  STRIP_TAC THEN MATCH_MP_TAC MODULE_ISOMORPHISM_KERNEL_IMAGE THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION; MODULE_PROD_MODULE;
               MODULE_HOMOMORPHISM_PAIRED; MODULE_LOCALIZATION_MAP; ETA_AX;
               PROD_MODULE; FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:(B#C)#A->bool` THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; MODULE_PROD_MODULE;
                 PROD_MODULE; EXISTS_PAIR_THM; IN_CROSS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:C`
      (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))) MP_TAC) THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_MAP; MODULE_LOCALEQUIV_EQ_0;
                 MODULE_PROD_MODULE; PROD_MODULE; IN_CROSS; PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `ring_mul r t u:A` THEN ASM_SIMP_TAC[RING_MUL_IN_MULTSYS] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `ring_mul r t u:A = ring_mul r u t` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_SYM]; ALL_TAC];
      ALL_TAC] THEN
    MODULE_ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`v:B#A->bool`; `w:C#A->bool`] THEN
    REWRITE_TAC[IMP_CONJ] THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `a:A`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`y:C`; `b:A`] THEN STRIP_TAC THEN
    EXISTS_TAC
     `module_localequiv r s (prod_module (M:B group#(A->B->B))
                                         (N:C group#(A->C->C)))
                        ((SND M b x,SND N a y),ring_mul r a b)` THEN
    MODULE_ASM_SIMP_TAC[MODULE_LOCALEQUIV_IN_CARRIER; MODULE_LOCALIZATION_MAP;
                        MODULE_PROD_MODULE; PROD_MODULE; IN_CROSS;
                        RING_MUL_IN_MULTSYS] THEN
    CONJ_TAC THEN MATCH_MP_TAC MODULE_LOCALEQUIV_EQ_CROSS THEN
    MODULE_NORM_TAC[RING_MUL_IN_MULTSYS]]);;

let ISOMORPHIC_LOCALIZATION_PROD_MODULE = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        ring_multsys r s /\ module r M /\ module r N
        ==> isomorphic_module (ring_localization r s)
             (module_localization r s (prod_module M N),
              prod_module (module_localization r s M)
                          (module_localization r s N))`,
  REWRITE_TAC[isomorphic_module] THEN
  SMT_TAC[MODULE_ISOMORPHISM_LOCALIZATION_PROD_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* The extension of a submodule n of M to S^-1 M, the set of the fractions   *)
(* x/a with x in n: it is the image of S^-1 n under the map induced by the   *)
(* inclusion, a submodule of S^-1 M, and localization commutes with the      *)
(* quotient: S^-1(M/n) ~= S^-1 M/S^-1 n. The contraction of a submodule of   *)
(* S^-1 M, the set of the x with x/1 in it, is a submodule of M; every       *)
(* submodule of S^-1 M is the extension of its contraction, so that          *)
(* contraction preserves and reflects inclusions, and S^-1 M is Noetherian   *)
(* when M is.                                                                *)
(* ------------------------------------------------------------------------- *)

let GROUP_IMAGE_MODULE_LOCALIZATION_MAP_INCLUSION = prove
 (`!r s (M:B group#(A->B->B)) n.
        ring_multsys r s /\ module r M /\ submodule r M n
        ==> group_image
             (FST(module_localization r s (module_on M n)),
              FST(module_localization r s M))
             (module_localization_map r s (module_on M n,M) (\x. x)) =
            {module_localequiv r s M (x,a) | x,a | x IN n /\ a IN s}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `module_on (M:B group#(A->B->B)) n`;
                 `M:B group#(A->B->B)`; `\x:B. x`]
    GROUP_IMAGE_MODULE_LOCALIZATION_MAP) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[group_image; IMAGE_ID; MODULE_MODULE_ON;
                 MODULE_MONOMORPHISM_INCLUSION;
                 MODULE_MONOMORPHISM_IMP_HOMOMORPHISM;
                 MATCH_MP CARRIER_MODULE_ON_SUBMODULE th]));;

let SUBMODULE_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)) n.
        ring_multsys r s /\ module r M /\ submodule r M n
        ==> submodule (ring_localization r s) (module_localization r s M)
              {module_localequiv r s M (x,a) | x,a | x IN n /\ a IN s}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`; `n:B->bool`]
    GROUP_IMAGE_MODULE_LOCALIZATION_MAP_INCLUSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUBMODULE_GROUP_IMAGE_GEN THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION; MODULE_MODULE_ON;
               MODULE_LOCALIZATION_MAP; MODULE_MONOMORPHISM_INCLUSION;
               MODULE_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let ISOMORPHIC_LOCALIZATION_QUOTIENT_MODULE = prove
 (`!r s (M:B group#(A->B->B)) n.
        ring_multsys r s /\ module r M /\ submodule r M n
        ==> isomorphic_module (ring_localization r s)
             (module_localization r s (quotient_module M n),
              quotient_module (module_localization r s M)
               {module_localequiv r s M (x,a) | x,a | x IN n /\ a IN s})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`; `n:B->bool`]
    GROUP_IMAGE_MODULE_LOCALIZATION_MAP_INCLUSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `module r (module_on (M:B group#(A->B->B)) n) /\
    module r (quotient_module M n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_MODULE_ON; MODULE_QUOTIENT_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:A->bool`; `module_on (M:B group#(A->B->B)) n`;
    `M:B group#(A->B->B)`; `quotient_module (M:B group#(A->B->B)) n`;
    `\x:B. x`; `right_coset (FST(M:B group#(A->B->B))) n`]
   SHORT_EXACT_MODULE_SEQUENCE_LOCALIZATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[module_on;
                 MODULE_VAR_RULE SHORT_EXACT_MODULE_SEQUENCE_SUBMODULE];
    REWRITE_TAC[short_exact_module_sequence; module_exactness]] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_EPIMORPHISM_QUOTIENT THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION]);;

let SUBMODULE_MODULE_LOCALIZATION_EXTENSION_CONTRACTION = prove
 (`!r s (M:B group#(A->B->B)) n.
        ring_multsys r s /\ module r M /\
        submodule (ring_localization r s) (module_localization r s M) n
        ==> {module_localequiv r s M (x,a) | x,a |
             x IN {x | x IN group_carrier(FST M) /\
                       module_fractionate r s M x IN n} /\
             a IN s} = n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [submodule]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET)
                             ASSUME_TAC) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `w:B#A->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[MODULE_LOCALEQUIV_SPLIT] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER; RING_1];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `w IN group_carrier(FST(module_localization r s (M:B group#(A->B->B))))`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:B` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `module_fractionate r s (M:B group#(A->B->B)) x =
      SND(module_localization r s M) (ring_fractionate r s a)
         (module_localequiv r s M (x,a))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[module_fractionate; ring_fractionate; MODULE_LOCALIZATION;
                   RING_MULTSYS; RING_1] THEN
      MODULE_LOCALEQUIV_EQ_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER; RING_MULTSYS] THEN
      ASM_MESON_TAC[RING_MULTSYS]]]);;

let SUBMODULE_MODULE_LOCALIZATION_CONTRACTION = prove
 (`!r s (M:B group#(A->B->B)) n.
        ring_multsys r s /\ module r M /\
        submodule (ring_localization r s) (module_localization r s M) n
        ==> submodule r M
              {x | x IN group_carrier(FST M) /\
                   module_fractionate r s M x IN n}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(MODULE_VAR_RULE SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
  EXISTS_TAC
   `restrict_scalars (ring_fractionate r s)
      (module_localization r s (M:B group#(A->B->B)))` THEN
  ASM_SIMP_TAC[ETA_AX; MODULE_HOMOMORPHISM_FRACTIONATE] THEN
  MATCH_MP_TAC SUBMODULE_RESTRICT_SCALARS_GEN THEN
  EXISTS_TAC `ring_localization r (s:A->bool)` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE]);;

let MODULE_LOCALIZATION_CONTRACTION_SUBSET = prove
 (`!r s (M:B group#(A->B->B)) n n'.
        ring_multsys r s /\ module r M /\
        submodule (ring_localization r s) (module_localization r s M) n /\
        submodule (ring_localization r s) (module_localization r s M) n'
        ==> ({x | x IN group_carrier(FST M) /\
                  module_fractionate r s M x IN n} SUBSET
             {x | x IN group_carrier(FST M) /\
                  module_fractionate r s M x IN n'} <=>
             n SUBSET n')`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL [ALL_TAC; SET_TAC[]] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `n':(B#A->bool)->bool`]
    SUBMODULE_MODULE_LOCALIZATION_EXTENSION_CONTRACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `n:(B#A->bool)->bool`]
    SUBMODULE_MODULE_LOCALIZATION_EXTENSION_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    GEN_REWRITE_TAC LAND_CONV [SYM th1] THEN
    GEN_REWRITE_TAC RAND_CONV [SYM th2])) THEN
  ASM SET_TAC[]);;

let NOETHERIAN_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M /\ noetherian_module r M
        ==> noetherian_module (ring_localization r s)
                              (module_localization r s M)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[noetherian_module] THEN
  X_GEN_TAC `n:(B#A->bool)->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
    MODULE_MODULE_LOCALIZATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
    MODULE_HOMOMORPHISM_FRACTIONATE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC
   `c = {x | x IN group_carrier(FST(M:B group#(A->B->B))) /\
             module_fractionate r s M x IN n}` THEN
  SUBGOAL_THEN `submodule r (M:B group#(A->B->B)) c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    MATCH_MP_TAC SUBMODULE_MODULE_LOCALIZATION_CONTRACTION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:B->bool` o
    GEN_REWRITE_RULE I [noetherian_module]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `IMAGE (module_fractionate r s (M:B group#(A->B->B))) b` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM SET_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `n:(B#A->bool)->bool`]
    SUBMODULE_MODULE_LOCALIZATION_EXTENSION_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `a:A`] THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_LOCALEQUIV_IN_SPAN THEN ASM_REWRITE_TAC[] THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Localization and tensor products. First, (x,y) |-> (x/1) (x) (y/1) is a   *)
(* bilinear map over r into S^-1 M (x)_{S^-1 r} S^-1 N.                      *)
(* ------------------------------------------------------------------------- *)

let MODULE_BILINEAR_TENSOR_FRACTIONATE = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        ring_multsys r s /\ module r M /\ module r N
        ==> module_bilinear r
             (M,N,
              restrict_scalars (ring_fractionate r s)
               (tensor_module (ring_localization r s)
                 (module_localization r s M,module_localization r s N)))
             (\x y. pure_tensor (ring_localization r s)
                      (module_localization r s M,module_localization r s N)
                      (module_fractionate r s M x)
                      (module_fractionate r s N y))`,
  REWRITE_TAC[restrict_scalars] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
                 `module_localization r s (M:B group#(A->B->B))`;
                 `module_localization r s (N:C group#(A->C->C))`]
                PURE_TENSOR_BILINEAR_GEN) THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                MODULE_HOMOMORPHISM_FRACTIONATE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:C group#(A->C->C)`]
                MODULE_HOMOMORPHISM_FRACTIONATE) THEN
  ASM_REWRITE_TAC[restrict_scalars; module_homomorphism;
                  GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_BILINEAR_GEN] THEN
  ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* S^-1(M (x)_r N) ~= S^-1 M (x)_{S^-1 r} S^-1 N, with (x (x) y)/1 |->       *)
(* (x/1) (x) (y/1); the inverse sends (x/a) (x) (y/b) to (x (x) y)/(a b).    *)
(* The isomorphism is the composite of the inverse of S^-1 r (x) (M (x) N)   *)
(* ~= S^-1(M (x) N), of the isomorphism S^-1 r (x) (M (x) N) ~=              *)
(* (S^-1 r (x) M) (x) (S^-1 r (x) N) (BASE_CHANGE_TENSOR_MODULE of           *)
(* Algebra/tensor.ml) and of the tensor product of S^-1 r (x) M ~= S^-1 M    *)
(* and S^-1 r (x) N ~= S^-1 N (MODULE_ISOMORPHISM_BASE_CHANGE_LOCALIZATION). *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_LOCALIZATION_TENSOR = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        ring_multsys r s /\ module r M /\ module r N
        ==> ?k. module_isomorphism (ring_localization r s)
                 (module_localization r s (tensor_module r (M,N)),
                  tensor_module (ring_localization r s)
                   (module_localization r s M,module_localization r s N)) k /\
                !x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                      ==> k(module_fractionate r s (tensor_module r (M,N))
                              (pure_tensor r (M,N) x y)) =
                          pure_tensor (ring_localization r s)
                           (module_localization r s M,
                            module_localization r s N)
                           (module_fractionate r s M x)
                           (module_fractionate r s N y)`,
  let tensor_iso = REWRITE_RULE
   [TAUT `p /\ q /\ r /\ s ==> t <=> r /\ s ==> p /\ q ==> t`]
   MODULE_ISOMORPHISM_TENSOR_MODULE_MAP
  and compose th th' = MATCH_MP MODULE_ISOMORPHISM_COMPOSE (CONJ th th')
  and take l = DISCH_THEN(CHOOSE_THEN(CONJUNCTS_THEN2
        (LABEL_TAC l) (LABEL_TAC(l ^ "_values")))) in
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun (l,m) ->
      MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; m]
        MODULE_ISOMORPHISM_BASE_CHANGE_LOCALIZATION_UNIT) THEN
      ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN take l)
   ["left",`M:B group#(A->B->B)`; "right",`N:C group#(A->C->C)`;
    "source",`tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_localization r (s:A->bool)`;
                 `ring_fractionate r (s:A->bool)`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`] BASE_CHANGE_TENSOR_MODULE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE] THEN take "middle" THEN
  USE_THEN "source" (CHOOSE_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inverse")
    STRIP_ASSUME_TAC) o MATCH_MP MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  USE_THEN "left" (fun th -> USE_THEN "right" (fun th' ->
    MP_TAC(MATCH_MP tensor_iso (CONJ th th')))) THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; RING_HOMOMORPHISM_FRACTIONATE] THEN
  DISCH_THEN(fun outer -> USE_THEN "middle" (fun middle ->
    USE_THEN "inverse" (fun inner ->
      let th = compose (compose inner middle) outer in
      EXISTS_TAC(rand(concl th)) THEN REWRITE_TAC[th; o_THM]))) THEN
  REPEAT STRIP_TAC THEN
  REMOVE_THEN "source_values" (fun th ->
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC
     [GSYM th; TENSOR_MODULE_MAP_GEN; BASE_CHANGE_MODULE;
      MODULE_BASE_CHANGE_MODULE; MODULE_MODULE_LOCALIZATION;
      MODULE_ISOMORPHISM_IMP_HOMOMORPHISM; MODULE_ALGEBRA_MODULE;
      MODULE_TENSOR_MODULE; PURE_TENSOR_BILINEAR_GEN; ALGEBRA_MODULE;
      RING_HOMOMORPHISM_FRACTIONATE; RING_1]));;

let ISOMORPHIC_LOCALIZATION_TENSOR = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        ring_multsys r s /\ module r M /\ module r N
        ==> isomorphic_module (ring_localization r s)
             (module_localization r s (tensor_module r (M,N)),
              tensor_module (ring_localization r s)
               (module_localization r s M,module_localization r s N))`,
  REWRITE_TAC[isomorphic_module] THEN
  SMT_TAC[MODULE_ISOMORPHISM_LOCALIZATION_TENSOR]);;

(* ------------------------------------------------------------------------- *)
(* Localization and flatness. Base change along r -> S^-1 r preserves        *)
(* injections, by comparison with S^-1 u; with the factors swapped this says *)
(* that S^-1 r is a flat r-module, by FLAT_MODULE_EQ_TENSOR_MONOMORPHISM of  *)
(* Algebra/flat.ml. And S^-1 M is flat over S^-1 r when M is flat over r, as *)
(* the base change of M. An ideal j disjoint from s extends to a proper      *)
(* ideal of S^-1 r (MODULE_IDEAL_PRODUCT_LOCALIZATION_PROPER).               *)
(* ------------------------------------------------------------------------- *)

let MODULE_MONOMORPHISM_BASE_CHANGE_MAP_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        ring_multsys r s /\ module r M /\ module r N /\
        module_monomorphism r (M,N) u
        ==> module_monomorphism (ring_localization r s)
             (base_change_module (r,ring_localization r s)
                                 (ring_fractionate r s) M,
              base_change_module (r,ring_localization r s)
                                 (ring_fractionate r s) N)
             (base_change_map (r,ring_localization r s) (ring_fractionate r s)
                              (M,N) u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_localization r (s:A->bool)`;
    `ring_fractionate r (s:A->bool)`; `M:B group#(A->B->B)`;
    `N:C group#(A->C->C)`; `u:B->C`] (MODULE_VAR_RULE BASE_CHANGE_MAP)) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:C group#(A->C->C)`]
                MODULE_ISOMORPHISM_BASE_CHANGE_LOCALIZATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                MODULE_ISOMORPHISM_BASE_CHANGE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `k1:(((A#A->bool)#B->A)->bool)->(B#A->bool)` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `k2:(((A#A->bool)#C->A)->bool)->(C#A->bool)` STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`ring_localization r (s:A->bool)`;
    `base_change_module (r,ring_localization r s) (ring_fractionate r s)
                        (M:B group#(A->B->B))`;
    `base_change_module (r,ring_localization r s) (ring_fractionate r s)
                        (N:C group#(A->C->C))`;
    `module_localization r s (M:B group#(A->B->B))`;
    `module_localization r s (N:C group#(A->C->C))`]
   MODULE_MONOMORPHISM_SQUARE) THEN
  MAP_EVERY EXISTS_TAC
   [`module_localization_map r s
      (M:B group#(A->B->B),N:C group#(A->C->C)) u`;
    `k1:(((A#A->bool)#B->A)->bool)->(B#A->bool)`;
    `k2:(((A#A->bool)#C->A)->bool)->(C#A->bool)`] THEN
  ASM_SIMP_TAC[MODULE_MONOMORPHISM_MODULE_LOCALIZATION_MAP;
               MODULE_ISOMORPHISM_IMP_MONOMORPHISM] THEN
  MATCH_MP_TAC(MODULE_VAR_RULE
    MODULE_HOMOMORPHISMS_EQ_FROM_BASE_CHANGE_MODULE) THEN
  EXISTS_TAC `module_localization r s (N:C group#(A->C->C))` THEN
  ASM_SIMP_TAC[RING_1; MODULE_1_SMUL_GEN; MODULE_MODULE_LOCALIZATION;
               MODULE_FRACTIONATE_IN_CARRIER;
               MODULE_LOCALIZATION_MAP_FRACTIONATE] THEN
  CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THENL
   [EXISTS_TAC
     `base_change_module (r,ring_localization r s) (ring_fractionate r s)
                         (N:C group#(A->C->C))`;
    EXISTS_TAC `module_localization r s (M:B group#(A->B->B))`] THEN
  ASM_SIMP_TAC[ETA_AX; MODULE_ISOMORPHISM_IMP_HOMOMORPHISM;
               MODULE_LOCALIZATION_MAP]);;

let FLAT_MODULE_RING_LOCALIZATION = prove
 (`!(r:A ring) s.
        ring_multsys r s
        ==> flat_module r (algebra_module (r,ring_localization r s)
                                         (ring_fractionate r s))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  ASM_SIMP_TAC[FLAT_MODULE_EQ_TENSOR_MONOMORPHISM; MODULE_ALGEBRA_MODULE] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`G1:A group`; `e1:A->A->A`; `G2:A group`; `e2:A->A->A`; `u:A->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [module_monomorphism]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    MODULE_MONOMORPHISM_TENSOR_MODULE_MAP_SWAP o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G1:A group,e1:A->A->A)`;
                 `(G2:A group,e2:A->A->A)`; `u:A->A`]
                MODULE_MONOMORPHISM_BASE_CHANGE_MAP_LOCALIZATION) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE; base_change_module;
                  base_change_map; FST] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `algebra_module (r:A ring,ring_localization r (s:A->bool))
                    (ring_fractionate r s)`;
    `(G1:A group,e1:A->A->A)`;
    `algebra_module (r:A ring,ring_localization r (s:A->bool))
                    (ring_fractionate r s)`;
    `(G2:A group,e2:A->A->A)`; `\z:A#A->bool. z`; `u:A->A`]
   TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_HOMOMORPHISM_ID]);;

let FLAT_MODULE_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M /\ flat_module r M
        ==> flat_module (ring_localization r s) (module_localization r s M)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  MP_TAC(ISPECL
   [`ring_localization r (s:A->bool)`;
    `module_localization r s (M:B group#(A->B->B))`;
    `base_change_module (r,ring_localization r s) (ring_fractionate r s)
                        (M:B group#(A->B->B))`]
   ISOMORPHIC_MODULE_FLATNESS) THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION; ISOMORPHIC_LOCALIZATION_BASE_CHANGE;
               FLAT_MODULE_BASE_CHANGE]);;

let MODULE_IDEAL_PRODUCT_LOCALIZATION_PROPER = prove
 (`!r s (j:A->bool).
        ring_multsys r s /\ ring_ideal r j /\ j INTER s = {}
        ==> ~(module_ideal_product r
               (algebra_module (r,ring_localization r s)
                               (ring_fractionate r s))
               j (ring_carrier(ring_localization r s)) =
              ring_carrier(ring_localization r s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `j:A->bool`]
    PROPER_IDEAL_LOCALIZATION) THEN
  ASM_REWRITE_TAC[proper_ideal; PSUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_ideal_product r
      (algebra_module (r,ring_localization r s) (ring_fractionate r s))
      j (ring_carrier(ring_localization r s)) SUBSET
    {ring_localequiv r s (a,b) | a,b | a IN j /\ (b:A) IN s}`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_ALGEBRA_SUBSET THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[ring_fractionate; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `ring_1 r:A`] THEN
    ASM_SMT_TAC[ring_multsys];
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Local-global principles, localizing at the complements of the maximal     *)
(* ideals m: an element is zero, a module is trivial, a homomorphism is      *)
(* injective, or surjective, exactly when this holds after localization at   *)
(* every m. They rest on one fact (IN_SUBMODULE_LOCALLY): y lies in the      *)
(* submodule n as soon as for every m some t outside m brings y into n,      *)
(* since otherwise the conductor {a | a y IN n} lies in a maximal ideal.     *)
(* That is, y lies in n when y/1 lies in the extension of n at every m       *)
(* (IN_SUBMODULE_LOCALIZATIONS); for the image and the kernel of a           *)
(* homomorphism these extensions are the image and the kernel of the         *)
(* localized map.                                                            *)
(* ------------------------------------------------------------------------- *)

let IN_SUBMODULE_LOCALLY = prove
 (`!r (M:B group#(A->B->B)) n y.
        module r M /\ submodule r M n /\ y IN group_carrier(FST M)
        ==> (y IN n <=>
             !m. maximal_ideal r m
                 ==> ?t. t IN ring_carrier r /\ ~(t IN m) /\ SND M t y IN n)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `ring_1 r:A` THEN
    ASM_SIMP_TAC[RING_1; MODULE_1_SMUL_GEN] THEN
    ASM_MESON_TAC[MAXIMAL_IMP_PROPER_IDEAL; PROPER_IDEAL];
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `{a | a IN ring_carrier r /\ SND (M:B group#(A->B->B)) a y IN n}`]
     MAXIMAL_SUPERIDEAL_EXISTS) THEN
    ASM_SIMP_TAC[PROPER_IDEAL; RING_IDEAL_MODULE_CONDUCTOR; IN_ELIM_THM;
                 RING_1; MODULE_1_SMUL_GEN] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; NOT_EXISTS_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN SET_TAC[]]);;

let IN_SUBMODULE_LOCALIZATIONS = prove
 (`!r (M:B group#(A->B->B)) n y.
        module r M /\ submodule r M n /\ y IN group_carrier(FST M)
        ==> (y IN n <=>
             !m. maximal_ideal r m
                 ==> module_fractionate r (ring_carrier r DIFF m) M y IN
                     {module_localequiv r (ring_carrier r DIFF m) M (x,a) |
                      x,a | x IN n /\ a IN ring_carrier r DIFF m})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `n:B->bool`; `y:B`]
    IN_SUBMODULE_LOCALLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[module_fractionate; MODULE_LOCALEQUIV_IN_EXTENSION;
               RING_MULTSYS_MAXIMAL_COMPLEMENT; RING_MULTSYS] THEN
  REWRITE_TAC[IN_DIFF; CONJ_ASSOC]);;

let MODULE_EQ_0_LOCALIZATIONS = prove
 (`!r (M:B group#(A->B->B)) x.
        module r M /\ x IN group_carrier(FST M)
        ==> (x = group_id(FST M) <=>
             !m. maximal_ideal r m
                 ==> module_fractionate r (ring_carrier r DIFF m) M x =
                     group_id(FST(module_localization r
                                   (ring_carrier r DIFF m) M)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                 `{group_id(FST(M:B group#(A->B->B)))}`; `x:B`]
         IN_SUBMODULE_LOCALLY) THEN
  ASM_SIMP_TAC[MODULE_VAR_RULE SUBMODULE_TRIVIAL; IN_SING;
               MODULE_FRACTIONATE_EQ_0; RING_MULTSYS_MAXIMAL_COMPLEMENT;
               IN_DIFF; CONJ_ASSOC]);;

let MODULE_TRIVIAL_LOCALIZATIONS = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (trivial_group(FST M) <=>
             !m. maximal_ideal r m
                 ==> trivial_group(FST(module_localization r
                                        (ring_carrier r DIFF m) M)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  ASM_SIMP_TAC[TRIVIAL_GROUP_MODULE_LOCALIZATION;
               RING_MULTSYS_MAXIMAL_COMPLEMENT] THEN
  REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_EQ_0_LOCALIZATIONS] THEN
  ASM_MESON_TAC[MODULE_FRACTIONATE_IN_CARRIER;
                RING_MULTSYS_MAXIMAL_COMPLEMENT]);;

let MODULE_MONOMORPHISM_LOCALIZATIONS = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        module r M /\ module r N /\ module_homomorphism r (M,N) u
        ==> (module_monomorphism r (M,N) u <=>
             !m. maximal_ideal r m
                 ==> module_monomorphism
                      (ring_localization r (ring_carrier r DIFF m))
                      (module_localization r (ring_carrier r DIFF m) M,
                       module_localization r (ring_carrier r DIFF m) N)
                      (module_localization_map r (ring_carrier r DIFF m)
                                               (M,N) u))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MODULE_MONOMORPHISM_MODULE_LOCALIZATION_MAP THEN
    ASM_SIMP_TAC[RING_MULTSYS_MAXIMAL_COMPLEMENT];
    DISCH_TAC THEN ASM_REWRITE_TAC[MODULE_MONOMORPHISM_ALT]] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_EQ_0_LOCALIZATIONS] THEN
  X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_MAXIMAL_COMPLEMENT) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:A->bool`) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_ALT] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER; MODULE_FRACTIONATE_ID;
               MODULE_LOCALIZATION_MAP_FRACTIONATE]);;

let MODULE_EPIMORPHISM_LOCALIZATIONS = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        module r M /\ module r N /\ module_homomorphism r (M,N) u
        ==> (module_epimorphism r (M,N) u <=>
             !m. maximal_ideal r m
                 ==> module_epimorphism
                      (ring_localization r (ring_carrier r DIFF m))
                      (module_localization r (ring_carrier r DIFF m) M,
                       module_localization r (ring_carrier r DIFF m) N)
                      (module_localization_map r (ring_carrier r DIFF m)
                                               (M,N) u))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MODULE_EPIMORPHISM_MODULE_LOCALIZATION_MAP THEN
    ASM_SIMP_TAC[RING_MULTSYS_MAXIMAL_COMPLEMENT];
    ASM_SIMP_TAC[MODULE_EPIMORPHISM; MODULE_LOCALIZATION_MAP;
                 GROUP_IMAGE_MODULE_LOCALIZATION_MAP;
                 RING_MULTSYS_MAXIMAL_COMPLEMENT] THEN
    DISCH_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[group_image; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:C` THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`;
                 `group_image (FST(M:B group#(A->B->B)),
                               FST(N:C group#(A->C->C))) (u:B->C)`;
                 `y:C`] IN_SUBMODULE_LOCALIZATIONS) THEN
  ASM_SIMP_TAC[SUBMODULE_GROUP_IMAGE_GEN; MODULE_FRACTIONATE_IN_CARRIER;
               RING_MULTSYS_MAXIMAL_COMPLEMENT]);;

(* ------------------------------------------------------------------------- *)
(* Exactness is a local property: (u,v) is exact iff all its localizations   *)
(* at maximal ideals are exact.                                              *)
(* ------------------------------------------------------------------------- *)

let MODULE_EXACTNESS_LOCALIZATIONS = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     u v.
        module r M1 /\ module r M2 /\ module r M3 /\
        module_homomorphism r (M1,M2) u /\ module_homomorphism r (M2,M3) v
        ==> (module_exactness r (M1,M2,M3) (u,v) <=>
             !m. maximal_ideal r m
                 ==> module_exactness
                      (ring_localization r (ring_carrier r DIFF m))
                      (module_localization r (ring_carrier r DIFF m) M1,
                       module_localization r (ring_carrier r DIFF m) M2,
                       module_localization r (ring_carrier r DIFF m) M3)
                      (module_localization_map r (ring_carrier r DIFF m)
                                               (M1,M2) u,
                       module_localization_map r (ring_carrier r DIFF m)
                                               (M2,M3) v))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_LOCALIZATION_MAP_EXACTNESS THEN
    ASM_SIMP_TAC[RING_MULTSYS_MAXIMAL_COMPLEMENT];
    ASM_SIMP_TAC[module_exactness; MODULE_LOCALIZATION_MAP;
                 GROUP_IMAGE_MODULE_LOCALIZATION_MAP;
                 GROUP_KERNEL_MODULE_LOCALIZATION_MAP;
                 RING_MULTSYS_MAXIMAL_COMPLEMENT] THEN
    DISCH_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `!c. s SUBSET c /\ t SUBSET c /\ (!y:C. y IN c ==> (y IN s <=> y IN t))
        ==> s = t`) THEN
  EXISTS_TAC `group_carrier(FST(M2:C group#(A->C->C)))` THEN
  REWRITE_TAC[GROUP_KERNEL_SUBSET_CARRIER] THEN CONJ_TAC THENL
   [REWRITE_TAC[group_image; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ISPECL [`r:A ring`; `M2:C group#(A->C->C)`]
                   IN_SUBMODULE_LOCALIZATIONS;
                 SUBMODULE_GROUP_IMAGE_GEN; SUBMODULE_GROUP_KERNEL_GEN]]);;

(* ------------------------------------------------------------------------- *)
(* Localization at a prime p (s = ring_carrier r DIFF p, a multiplicative    *)
(* system by RING_MULTSYS_NONPRIME of Library/ringtheory.ml): the            *)
(* local-global principles also hold with all primes in place of the maximal *)
(* ideals.                                                                   *)
(* ------------------------------------------------------------------------- *)

let MODULE_EQ_0_LOCALIZATIONS_PRIME = prove
 (`!r (M:B group#(A->B->B)) x.
        module r M /\ x IN group_carrier(FST M)
        ==> (x = group_id(FST M) <=>
             !p. prime_ideal r p
                 ==> module_fractionate r (ring_carrier r DIFF p) M x =
                     group_id(FST(module_localization r
                                   (ring_carrier r DIFF p) M)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[MODULE_FRACTIONATE_ID; RING_MULTSYS_NONPRIME];
    ASM_SIMP_TAC[MODULE_EQ_0_LOCALIZATIONS] THEN
    MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL]]);;

let MODULE_TRIVIAL_LOCALIZATIONS_PRIME = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (trivial_group(FST M) <=>
             !p. prime_ideal r p
                 ==> trivial_group(FST(module_localization r
                                        (ring_carrier r DIFF p) M)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_SIMP_TAC[TRIVIAL_GROUP_MODULE_LOCALIZATION; RING_MULTSYS_NONPRIME];
    ASM_SIMP_TAC[MODULE_TRIVIAL_LOCALIZATIONS] THEN
    MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL]]);;

let MODULE_MONOMORPHISM_LOCALIZATIONS_PRIME = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        module r M /\ module r N /\ module_homomorphism r (M,N) u
        ==> (module_monomorphism r (M,N) u <=>
             !p. prime_ideal r p
                 ==> module_monomorphism
                      (ring_localization r (ring_carrier r DIFF p))
                      (module_localization r (ring_carrier r DIFF p) M,
                       module_localization r (ring_carrier r DIFF p) N)
                      (module_localization_map r (ring_carrier r DIFF p)
                                               (M,N) u))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MODULE_MONOMORPHISM_MODULE_LOCALIZATION_MAP THEN
    ASM_SIMP_TAC[RING_MULTSYS_NONPRIME];
    DISCH_TAC THEN ASM_SIMP_TAC[MODULE_MONOMORPHISM_LOCALIZATIONS] THEN
    ASM_MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL]]);;

let MODULE_EPIMORPHISM_LOCALIZATIONS_PRIME = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        module r M /\ module r N /\ module_homomorphism r (M,N) u
        ==> (module_epimorphism r (M,N) u <=>
             !p. prime_ideal r p
                 ==> module_epimorphism
                      (ring_localization r (ring_carrier r DIFF p))
                      (module_localization r (ring_carrier r DIFF p) M,
                       module_localization r (ring_carrier r DIFF p) N)
                      (module_localization_map r (ring_carrier r DIFF p)
                                               (M,N) u))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MODULE_EPIMORPHISM_MODULE_LOCALIZATION_MAP THEN
    ASM_SIMP_TAC[RING_MULTSYS_NONPRIME];
    DISCH_TAC THEN ASM_SIMP_TAC[MODULE_EPIMORPHISM_LOCALIZATIONS] THEN
    ASM_MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL]]);;

let MODULE_EXACTNESS_LOCALIZATIONS_PRIME = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     u v.
        module r M1 /\ module r M2 /\ module r M3 /\
        module_homomorphism r (M1,M2) u /\ module_homomorphism r (M2,M3) v
        ==> (module_exactness r (M1,M2,M3) (u,v) <=>
             !p. prime_ideal r p
                 ==> module_exactness
                      (ring_localization r (ring_carrier r DIFF p))
                      (module_localization r (ring_carrier r DIFF p) M1,
                       module_localization r (ring_carrier r DIFF p) M2,
                       module_localization r (ring_carrier r DIFF p) M3)
                      (module_localization_map r (ring_carrier r DIFF p)
                                               (M1,M2) u,
                       module_localization_map r (ring_carrier r DIFF p)
                                               (M2,M3) v))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_LOCALIZATION_MAP_EXACTNESS THEN
    ASM_SIMP_TAC[RING_MULTSYS_NONPRIME];
    DISCH_TAC THEN ASM_SIMP_TAC[MODULE_EXACTNESS_LOCALIZATIONS] THEN
    ASM_MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL]]);;

(* ------------------------------------------------------------------------- *)
(* Flatness is a local property: M is flat over r iff its localizations at   *)
(* the maximal ideals (or at all prime ideals) are flat over the localized   *)
(* rings. For a monomorphism u: N' -> N, the comparison isomorphisms         *)
(* S^-1(N (x) M) ~= S^-1 N (x) S^-1 M turn S^-1(u (x) 1) into S^-1 u (x) 1,  *)
(* which is injective when S^-1 M is flat; so all localizations of the map   *)
(* j (x) M -> r (x) M for an ideal j are injective, and with them the map    *)
(* itself (MODULE_MONOMORPHISM_LOCALIZATIONS).                               *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_LOCALIZATIONS = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (flat_module r M <=>
             !m. maximal_ideal r m
                 ==> flat_module
                      (ring_localization r (ring_carrier r DIFF m))
                      (module_localization r (ring_carrier r DIFF m) M))`,
  let lemma = prove
   (`!r s (M:B group#(A->B->B)) (N':C group#(A->C->C)) (N:D group#(A->D->D)) u.
          ring_multsys r s /\ module r M /\ module r N' /\ module r N /\
          module_monomorphism r (N',N) u /\
          flat_module (ring_localization r s) (module_localization r s M)
          ==> module_monomorphism (ring_localization r s)
               (module_localization r s (tensor_module r (N',M)),
                module_localization r s (tensor_module r (N,M)))
               (module_localization_map r s
                 (tensor_module r (N',M),tensor_module r (N,M))
                 (tensor_module_map r (N',M) (N,M) u (\x. x)))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:D group#(A->D->D)`;
                   `M:B group#(A->B->B)`]
      MODULE_ISOMORPHISM_LOCALIZATION_TENSOR) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N':C group#(A->C->C)`;
                   `M:B group#(A->B->B)`]
      MODULE_ISOMORPHISM_LOCALIZATION_TENSOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `k1:(((C#B->A)->bool)#A->bool)->
         ((C#A->bool)#(B#A->bool)->A#A->bool)->bool` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN
     `k2:(((D#B->A)->bool)#A->bool)->
         ((D#A->bool)#(B#A->bool)->A#A->bool)->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC(ISPECL
     [`ring_localization r (s:A->bool)`;
      `module_localization r s
        (tensor_module r (N':C group#(A->C->C),M:B group#(A->B->B)))`;
      `module_localization r s
        (tensor_module r (N:D group#(A->D->D),M:B group#(A->B->B)))`;
      `tensor_module (ring_localization r s)
        (module_localization r s (N':C group#(A->C->C)),
         module_localization r s (M:B group#(A->B->B)))`;
      `tensor_module (ring_localization r s)
        (module_localization r s (N:D group#(A->D->D)),
         module_localization r s (M:B group#(A->B->B)))`]
     MODULE_MONOMORPHISM_SQUARE) THEN
    MAP_EVERY EXISTS_TAC
     [`tensor_module_map (ring_localization r s)
        (module_localization r s N',module_localization r s M)
        (module_localization r s N,module_localization r s M)
        (module_localization_map r s
          (N':C group#(A->C->C),N:D group#(A->D->D)) u) (\x:B#A->bool. x)`;
      `k1:(((C#B->A)->bool)#A->bool)->
          ((C#A->bool)#(B#A->bool)->A#A->bool)->bool`;
      `k2:(((D#B->A)->bool)#A->bool)->
          ((D#A->bool)#(B#A->bool)->A#A->bool)->bool`] THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_MAP; TENSOR_MODULE_MAP_GEN;
                 MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID;
                 MODULE_ISOMORPHISM_IMP_MONOMORPHISM;
                 FLAT_MODULE_TENSOR_MONOMORPHISM; MODULE_MODULE_LOCALIZATION;
                 MODULE_MONOMORPHISM_MODULE_LOCALIZATION_MAP] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_MODULE_LOCALIZATION THEN
    EXISTS_TAC
     `tensor_module (ring_localization r s)
       (module_localization r s (N:D group#(A->D->D)),
        module_localization r s (M:B group#(A->B->B)))` THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_LOCALIZATION_MAP_FRACTIONATE;
                 TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `module_localization r s
         (tensor_module r (N:D group#(A->D->D),M:B group#(A->B->B)))` THEN
      ASM_SIMP_TAC[ETA_AX; MODULE_LOCALIZATION_MAP; TENSOR_MODULE_MAP_GEN;
                   MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID;
                   MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module (ring_localization r s)
         (module_localization r s (N':C group#(A->C->C)),
          module_localization r s (M:B group#(A->B->B)))` THEN
      ASM_SIMP_TAC[ETA_AX; MODULE_LOCALIZATION_MAP; TENSOR_MODULE_MAP_GEN;
                   MODULE_MODULE_LOCALIZATION; MODULE_HOMOMORPHISM_ID;
                   MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
    EXISTS_TAC
     `restrict_scalars (ring_fractionate r (s:A->bool))
       (tensor_module (ring_localization r s)
         (module_localization r s (N:D group#(A->D->D)),
          module_localization r s (M:B group#(A->B->B))))` THEN
    ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID;
                 PURE_TENSOR_BILINEAR_GEN; MODULE_FRACTIONATE_IN_CARRIER;
                 MODULE_LOCALIZATION_MAP_FRACTIONATE; MODULE_LOCALIZATION_MAP;
                 MODULE_MODULE_LOCALIZATION] THEN
    CONJ_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THENL
     [EXISTS_TAC
       `restrict_scalars (ring_fractionate r (s:A->bool))
         (module_localization r s
           (tensor_module r (N:D group#(A->D->D),M:B group#(A->B->B))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
        EXISTS_TAC
         `tensor_module r (N:D group#(A->D->D),M:B group#(A->B->B))` THEN
        ASM_SIMP_TAC[ETA_AX; TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID;
                     MODULE_HOMOMORPHISM_FRACTIONATE; MODULE_TENSOR_MODULE];
        ALL_TAC];
      EXISTS_TAC
       `restrict_scalars (ring_fractionate r (s:A->bool))
         (tensor_module (ring_localization r s)
           (module_localization r s (N':C group#(A->C->C)),
            module_localization r s (M:B group#(A->B->B))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
        EXISTS_TAC
         `restrict_scalars (ring_fractionate r (s:A->bool))
           (module_localization r s
             (tensor_module r
               (N':C group#(A->C->C),M:B group#(A->B->B))))` THEN
        ASM_SIMP_TAC[ETA_AX; MODULE_HOMOMORPHISM_FRACTIONATE;
                     MODULE_TENSOR_MODULE];
        ALL_TAC]] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN THEN
    EXISTS_TAC `ring_localization r (s:A->bool)` THEN
    ASM_SIMP_TAC[ETA_AX; MODULE_ISOMORPHISM_IMP_HOMOMORPHISM;
                 TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID;
                 MODULE_LOCALIZATION_MAP; MODULE_MODULE_LOCALIZATION]) in
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FLAT_MODULE_MODULE_LOCALIZATION THEN
    ASM_SIMP_TAC[RING_MULTSYS_MAXIMAL_COMPLEMENT];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[FLAT_MODULE_INCLUSION] THEN
  X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_RING_IDEAL) THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    MODULE_MONOMORPHISM_LOCALIZATIONS o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_MODULE_MAP_GEN;
                 MODULE_RING_MODULE; MODULE_HOMOMORPHISM_ID;
                 MODULE_MONOMORPHISM_IMP_HOMOMORPHISM];
    DISCH_THEN SUBST1_TAC] THEN
  X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC lemma THEN
  ASM_SIMP_TAC[RING_MULTSYS_MAXIMAL_COMPLEMENT; MODULE_RING_MODULE]);;

let FLAT_MODULE_LOCALIZATIONS_PRIME = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (flat_module r M <=>
             !p. prime_ideal r p
                 ==> flat_module
                      (ring_localization r (ring_carrier r DIFF p))
                      (module_localization r (ring_carrier r DIFF p) M))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FLAT_MODULE_MODULE_LOCALIZATION THEN
    ASM_SIMP_TAC[RING_MULTSYS_NONPRIME];
    DISCH_TAC THEN ASM_SIMP_TAC[FLAT_MODULE_LOCALIZATIONS] THEN
    ASM_MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL]]);;
