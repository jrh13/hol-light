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
  REPEAT GEN_TAC THEN EQ_TAC THENL [DISCH_TAC; MESON_TAC[]] THEN
  ONCE_REWRITE_TAC[MESON[]
   `(!(x:A) (y:B). P x y
          ==> (f:A->B->C) x y = h ((g1:A->D) x) ((g2:B->E) y)) <=>
    (!w z x y. P x y /\ g1 x = w /\ g2 y = z ==> h w z = f x y)`] THEN
  REWRITE_TAC[GSYM SKOLEM_THM] THEN MAP_EVERY X_GEN_TAC [`w:D`; `z:E`] THEN
  ASM_CASES_TAC `?(x:A) (y:B). P x y /\ (g1:A->D) x = w /\ (g2:B->E) y = z`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `x0:A` (X_CHOOSE_TAC `y0:B`)) THEN
    EXISTS_TAC `(f:A->B->C) x0 y0` THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* MODULE_LOCALEQUIV_EQ_TAC is the tactic of this file for equations between *)
(* fractions. With ring_multsys r s and module r M among the assumptions     *)
(* (the ring must be the variable r:A ring), it turns an equation between    *)
(* classes of module_localequiv r s M into the equivalence of the            *)
(* representatives and proves that by the witness 1 in the definition and    *)
(* normalization in the module; it also proves the membership conditions     *)
(* that arise.                                                               *)
(* ------------------------------------------------------------------------- *)

let MODULE_LOCALEQUIV_EQ_TAC =
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  MODULE_PLAIN_DEEP_ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV; GROUP_INV;
                                 GROUP_MUL; GROUP_ID; RING_MULTSYS; RING_MUL;
                                 RING_1; RING_ADD] THEN
  REWRITE_TAC[module_localequiv] THEN
  MODULE_PLAIN_DEEP_ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_ID; RING_MULTSYS;
                                 RING_MUL; RING_1; RING_ADD] THEN
  REPEAT(CONJ_TAC ORELSE GEN_TAC ORELSE DISCH_TAC) THEN
  FIRST
   [EXISTS_TAC `ring_1 r:A` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; MODULE_NORM_TAC[]];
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
  let localization_neg_exists = prove
   (`!r s (M:B group#(A->B->B)).
          ring_multsys r s /\ module r M
          ==> ?f. !x a. x IN group_carrier(FST M) /\ a IN s
                        ==> f (module_localequiv r s M (x,a)) =
                            module_localequiv r s M (group_inv (FST M) x,a)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\p:B#A. FST p IN group_carrier(FST(M:B group#(A->B->B))) /\
               SND p IN s`;
      `\p:B#A. module_localequiv r s (M:B group#(A->B->B))
                 (group_inv (FST M) (FST p),SND p)`;
      `module_localequiv r s (M:B group#(A->B->B))`]
     FUNCTION_FACTORS_LEFT_GEN) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:B`; `a:A`; `y:B`; `b:A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV; GROUP_INV] THEN
      MATCH_MP_TAC MODULE_LOCALEQUIV_NEG THEN
      ASM_SIMP_TAC[MODULE_LOCALEQUIV_EQUIV];
      MESON_TAC[]])
  and localization_add_exists = prove
   (`!r s (M:B group#(A->B->B)).
          ring_multsys r s /\ module r M
          ==> ?f. !x a y b. x IN group_carrier(FST M) /\ a IN s /\
                            y IN group_carrier(FST M) /\ b IN s
                            ==> f (module_localequiv r s M (x,a))
                                  (module_localequiv r s M (y,b)) =
                                module_localequiv r s M
                                 (group_mul (FST M) (SND M b x) (SND M a y),
                                  ring_mul r a b)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\p q:B#A. FST p IN group_carrier(FST(M:B group#(A->B->B))) /\
                 SND p IN s /\
                 FST q IN group_carrier(FST M) /\ SND q IN s`;
      `\p q:B#A. module_localequiv r s (M:B group#(A->B->B))
                  (group_mul (FST M)
                    (SND M (SND q) (FST p)) (SND M (SND p) (FST q)),
                   ring_mul r (SND p) (SND q))`;
      `module_localequiv r s (M:B group#(A->B->B))`;
      `module_localequiv r s (M:B group#(A->B->B))`]
     FUNCTION_FACTORS_LEFT_GEN_2) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`x:B`; `a:A`; `x':B`; `a':A`; `y:B`; `b:A`; `y':B`; `b':A`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `group_mul (FST M) (SND M b x) (SND M a y) IN
          group_carrier(FST(M:B group#(A->B->B))) /\
        group_mul (FST M) (SND M b' x') (SND M a' y') IN
          group_carrier(FST M) /\
        ring_mul r a b IN s /\ ring_mul r a' b' IN s`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[GROUP_MUL; MODULE_SMUL_GEN; RING_MULTSYS];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV] THEN
      MATCH_MP_TAC MODULE_LOCALEQUIV_ADD THEN
      ASM_SIMP_TAC[MODULE_LOCALEQUIV_EQUIV];
      MESON_TAC[]])
  and localization_smul_exists = prove
   (`!r s (M:B group#(A->B->B)).
          ring_multsys r s /\ module r M
          ==> ?f. !c t x a. c IN ring_carrier r /\ t IN s /\
                            x IN group_carrier(FST M) /\ a IN s
                            ==> f (ring_localequiv r s (c,t))
                                  (module_localequiv r s M (x,a)) =
                                module_localequiv r s M
                                 (SND M c x,ring_mul r t a)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\(p:A#A) (q:B#A). FST p IN ring_carrier r /\ SND p IN s /\
                         FST q IN group_carrier(FST(M:B group#(A->B->B))) /\
                         SND q IN s`;
      `\(p:A#A) (q:B#A). module_localequiv r s (M:B group#(A->B->B))
                          (SND M (FST p) (FST q),ring_mul r (SND p) (SND q))`;
      `ring_localequiv r (s:A->bool)`;
      `module_localequiv r s (M:B group#(A->B->B))`]
     FUNCTION_FACTORS_LEFT_GEN_2) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`c:A`; `t:A`; `c':A`; `t':A`; `x:B`; `a:A`; `x':B`; `a':A`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `SND M c x IN group_carrier(FST(M:B group#(A->B->B))) /\
        SND M c' x' IN group_carrier(FST M) /\
        ring_mul (r:A ring) t a IN s /\ ring_mul r t' a' IN s`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[MODULE_SMUL_GEN; RING_MULTSYS]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV] THEN
      MATCH_MP_TAC MODULE_LOCALEQUIV_SMUL THEN
      ASM_SIMP_TAC[MODULE_LOCALEQUIV_EQUIV; RING_LOCALEQUIV_EQUIV];
      MESON_TAC[]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(lhand(rand(snd(strip_forall(concl module_localization))))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM(REWRITE_CONV[module_localization]
   `FST(module_localization r s (M:B group#(A->B->B)))`)] THEN
  MAP_EVERY ABBREV_TAC
   [`lneg = @f. !x a. x IN group_carrier(FST(M:B group#(A->B->B))) /\ a IN s
                      ==> f (module_localequiv r s M (x,a)) =
                          module_localequiv r s M (group_inv (FST M) x,a)`;
    `ladd = @f. !x a y b. x IN group_carrier(FST(M:B group#(A->B->B))) /\
                          a IN s /\ y IN group_carrier(FST M) /\ b IN s
                          ==> f (module_localequiv r s M (x,a))
                                (module_localequiv r s M (y,b)) =
                              module_localequiv r s M
                               (group_mul (FST M) (SND M b x) (SND M a y),
                                ring_mul r a b)`] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                localization_neg_exists) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                localization_add_exists) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RIGHT_FORALL_IMP_THM; IMP_CONJ; FORALL_IN_GSPEC] THEN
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
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[module_localization] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                  localization_smul_exists) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SELECT_RULE)]);;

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
(* and when x/a is zero. If some element of s kills M then S^-1 M is zero,   *)
(* and conversely when M is finitely generated; S^-1 M is finitely generated *)
(* when M is.                                                                *)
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
    SUBGOAL_THEN `g = (x:B) INSERT (g DELETE x)` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!y:B. y IN g ==> (t:B->A) y IN ring_carrier r`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE] THEN
    FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[MATCH_MP RING_MUL_SYM
     (CONJ (MP (SPEC `x:B` th) (ASSUME `(x:B) IN g`))
           (ISPECL [`r:A ring`; `g DELETE (x:B)`; `t:B->A`]
                   RING_PRODUCT))]) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th; MATCH_MP MODULE_SMUL_ID th;
                   RING_PRODUCT]);
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

let FINITELY_GENERATED_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M /\ finitely_generated_module r M
        ==> finitely_generated_module (ring_localization r s)
              (module_localization r s M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC o
    REWRITE_RULE[finitely_generated_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
    MODULE_MODULE_LOCALIZATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
    MODULE_HOMOMORPHISM_FRACTIONATE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
    MODULE_FRACTIONATE_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
    MODULE_LOCALIZATION_ELEMENT) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
    MODULE_LOCALEQUIV_SPLIT) THEN
  ASM_REWRITE_TAC[FST; restrict_scalars] THEN
  SPEC_TAC(`module_fractionate r s (G:B group,e:A->B->B)`,
           `h:B->B#A->bool`) THEN
  SPEC_TAC(`module_localization r s (G:B group,e:A->B->B)`,
           `L:(B#A->bool)group#((A#A->bool)->(B#A->bool)->(B#A->bool))`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`G':(B#A->bool)group`; `e':(A#A->bool)->(B#A->bool)->(B#A->bool)`;
    `h:B->B#A->bool`] THEN
  DISCH_THEN(LABEL_TAC "split") THEN DISCH_THEN(LABEL_TAC "elt") THEN
  REPEAT DISCH_TAC THEN REWRITE_TAC[finitely_generated_module] THEN
  EXISTS_TAC `IMAGE (h:B->B#A->bool) g` THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM SET_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
  MP_TAC(ISPECL [`ring_localization r s:(A#A->bool)ring`;
                 `(G':(B#A->bool)group,
                   e':(A#A->bool)->(B#A->bool)->(B#A->bool))`;
                 `IMAGE (h:B->B#A->bool) g`] SUBMODULE_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[submodule] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_span r (G:B group,e:A->B->B) g SUBSET
    {x | x IN group_carrier G /\
         (h:B->B#A->bool) x IN
         module_span (ring_localization r s) (G',e') (IMAGE h g)}`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN
      MAP_EVERY EXISTS_TAC
       [`G':(B#A->bool)group`;
        `\c. (e':(A#A->bool)->(B#A->bool)->(B#A->bool))
             (ring_fractionate r s c)`] THEN
      ASM_REWRITE_TAC[submodule] THEN
      ASM_SMT_TAC[RING_FRACTIONATE_IN_CARRIER];
      MP_TAC(ISPECL [`ring_localization r s:(A#A->bool)ring`;
                     `G':(B#A->bool)group`;
                     `e':(A#A->bool)->(B#A->bool)->(B#A->bool)`;
                     `IMAGE (h:B->B#A->bool) g`] MODULE_SPAN_SUPERSET) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[]];
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_TAC] THEN
  X_GEN_TAC `w:B#A->bool` THEN
  REMOVE_THEN "elt" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "split" (fun th -> ASM_SIMP_TAC[th]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER; RING_1]);;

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
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`; `x:B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  SUBGOAL_THEN `ring_1 r IN (s:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_1_IN_MULTSYS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
    MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:A#A->bool` THEN
  GEN_REWRITE_TAC LAND_CONV [IN_MODULE_ELEMENT_ANNIHILATOR] THEN
  ASM_CASES_TAC `z IN ring_carrier(ring_localization r (s:A->bool))` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `?a t:A. a IN ring_carrier r /\ t IN s /\ z = ring_localequiv r s (a,t)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `z IN ring_carrier(ring_localization r (s:A->bool))` THEN
      ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[module_fractionate; RING_LOCALEQUIV_IN_LOCALIZATION_IDEAL;
                 RING_IDEAL_MODULE_ELEMENT_ANNIHILATOR; FST] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`;
                   `(e:A->B->B) a x`; `ring_mul r (t:A) (ring_1 r)`]
      MODULE_LOCALEQUIV_EQ_0) THEN
    ASM_SIMP_TAC[FST; SND; RING_MUL_IN_MULTSYS] THEN
    MODULE_ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_MODULE_ELEMENT_ANNIHILATOR; FST; SND] THEN
    ASM_SMT_TAC[MODULE_MUL_SMUL; RING_MUL; SUBSET];
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_LOCALEQUIV_IN_CARRIER; MODULE_ELEMENT_ANNIHILATOR_SUBSET;
                  SUBSET]]);;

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
(* uniquely to an S^-1 r-linear map from S^-1 M, by x/a |-> (1/a) (f x).     *)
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
                !x. x IN group_carrier(FST M)
                    ==> g(module_fractionate r s M x) = f x`,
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
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN o
    check (fun th ->
      concl th = `module (r:A ring) (M:B group#(A->B->B))`)) THEN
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
(* S^-1 M is the base change of M along r -> S^-1 r, by c (x) x |-> c (x/1). *)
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
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
                MODULE_MODULE_LOCALIZATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
                MODULE_HOMOMORPHISM_FRACTIONATE) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_localization r (s:A->bool)`;
                 `ring_fractionate r (s:A->bool)`; `(G:B group,e:A->B->B)`]
                MODULE_BASE_CHANGE_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_localization r (s:A->bool)`;
                 `ring_fractionate r (s:A->bool)`; `(G:B group,e:A->B->B)`]
                MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[restrict_scalars] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_localization r (s:A->bool)`;
    `ring_fractionate r (s:A->bool)`; `G:B group`; `e:A->B->B`;
    `FST(module_localization r s (G:B group,e:A->B->B))`;
    `SND(module_localization r s (G:B group,e:A->B->B))`;
    `module_fractionate r s (G:B group,e:A->B->B)`] BASE_CHANGE_LIFT) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  ABBREV_TAC
   `fwd = tensor_lift r
           (algebra_module (r,ring_localization r s) (ring_fractionate r s),
            (G:B group,e:A->B->B))
           (FST(module_localization r s (G,e)),
            (\a. SND(module_localization r s (G,e)) (ring_fractionate r s a)))
           (\c x. SND(module_localization r s (G,e)) c
                    (module_fractionate r s (G,e) x))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`;
    `base_change_module (r,ring_localization r s) (ring_fractionate r s)
                        (G:B group,e:A->B->B)`;
    `pure_tensor r
      (algebra_module (r,ring_localization r s) (ring_fractionate r s),
       (G:B group,e:A->B->B)) (ring_1(ring_localization r s))`]
   MODULE_LOCALIZATION_UNIVERSAL) THEN
  ASM_REWRITE_TAC[restrict_scalars] THEN
  DISCH_THEN(X_CHOOSE_THEN `bwd:(B#A->bool)->(((A#A->bool)#B->A)->bool)`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `fwd:(((A#A->bool)#B->A)->bool)->(B#A->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
                 `module_localization r s (G:B group,e:A->B->B)`]
                MODULE_1_SMUL_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`ring_localization r (s:A->bool)`;
    `base_change_module (r,ring_localization r s) (ring_fractionate r s)
                        (G:B group,e:A->B->B)`;
    `module_localization r s (G:B group,e:A->B->B)`;
    `fwd:(((A#A->bool)#B->A)->bool)->(B#A->bool)`;
    `bwd:(B#A->bool)->(((A#A->bool)#B->A)->bool)`]
   MODULE_ISOMORPHISMS_IMP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[module_isomorphisms] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `ring_localization r (s:A->bool)`;
        `ring_fractionate r (s:A->bool)`; `G:B group`; `e:A->B->B`;
        `FST(base_change_module (r,ring_localization r s)
                (ring_fractionate r s) (G:B group,e:A->B->B))`;
        `SND(base_change_module (r,ring_localization r s)
                (ring_fractionate r s) (G:B group,e:A->B->B))`;
        `(bwd:(B#A->bool)->(((A#A->bool)#B->A)->bool)) o
         (fwd:(((A#A->bool)#B->A)->bool)->(B#A->bool))`;
        `\z:((A#A->bool)#B->A)->bool. z`]
       MODULE_HOMOMORPHISMS_EQ_FROM_BASE_CHANGE_MODULE) THEN
      ASM_REWRITE_TAC[PAIR; o_THM; MODULE_HOMOMORPHISM_ID] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC `module_localization r s (G:B group,e:A->B->B)` THEN
          ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[RING_1; MODULE_FRACTIONATE_IN_CARRIER]];
        SIMP_TAC[]];
      MP_TAC(ISPECL
       [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`;
        `module_localization r s (G:B group,e:A->B->B)`;
        `(fwd:(((A#A->bool)#B->A)->bool)->(B#A->bool)) o
         (bwd:(B#A->bool)->(((A#A->bool)#B->A)->bool))`;
        `\w:B#A->bool. w`]
       MODULE_HOMOMORPHISMS_EQ_FROM_MODULE_LOCALIZATION) THEN
      ASM_REWRITE_TAC[o_THM; MODULE_HOMOMORPHISM_ID] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC
           `base_change_module (r,ring_localization r s) (ring_fractionate r s)
                               (G:B group,e:A->B->B)` THEN
          ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[RING_1; MODULE_FRACTIONATE_IN_CARRIER]];
        SIMP_TAC[]]];
    SIMP_TAC[]]);;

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
    MODULE_ISOMORPHISM_BASE_CHANGE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(((A#A->bool)#B->A)->bool)->(B#A->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_localization r (s:A->bool)`;
                 `ring_fractionate r (s:A->bool)`; `M:B group#(A->B->B)`;
                 `b:B->bool`] MODULE_BASIS_BASE_CHANGE_MODULE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (module_fractionate r s (M:B group#(A->B->B))) b =
    IMAGE (k:(((A#A->bool)#B->A)->bool)->(B#A->bool))
     (IMAGE (pure_tensor r (algebra_module (r,ring_localization r s)
                                (ring_fractionate r s),M)
                             (ring_1 (ring_localization r s))) b)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN MATCH_MP_TAC IMAGE_EQ THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[module_basis; MODULE_INDEPENDENT_IMP_SUBSET; SUBSET; PAIR];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_1] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
                   `module_localization r s (M:B group#(A->B->B))`]
      MODULE_1_SMUL_GEN) THEN
    ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION; MODULE_FRACTIONATE_IN_CARRIER];
    MATCH_MP_TAC MODULE_BASIS_ISOMORPHIC_IMAGE_GEN THEN
    EXISTS_TAC `base_change_module (r,ring_localization r s)
                  (ring_fractionate r s) (M:B group#(A->B->B))` THEN
    ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION; MODULE_BASE_CHANGE_MODULE;
                 RING_HOMOMORPHISM_FRACTIONATE]]);;

let MODULE_FRACTIONATE_INJECTIVE_ON_BASIS = prove
 (`!r s (M:B group#(A->B->B)) b.
        ring_multsys r s /\ ~(ring_0 r IN s) /\
        module r M /\ module_basis r M b
        ==> !x y. x IN b /\ y IN b /\
                  module_fractionate r s M x = module_fractionate r s M y
                  ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
    MODULE_ISOMORPHISM_BASE_CHANGE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(((A#A->bool)#B->A)->bool)->(B#A->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_localization r (s:A->bool)`;
                 `ring_fractionate r (s:A->bool)`; `M:B group#(A->B->B)`;
                 `b:B->bool`] MODULE_BASIS_BASE_CHANGE_MODULE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE; TRIVIAL_RING_LOCALIZATION] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`; `b:B->bool`]
      MODULE_BASIS_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`ring_localization r (s:A->bool)`;
    `FST(base_change_module (r,ring_localization r s)
          (ring_fractionate r s) (M:B group#(A->B->B)))`;
    `SND(base_change_module (r,ring_localization r s)
          (ring_fractionate r s) (M:B group#(A->B->B)))`;
    `IMAGE (pure_tensor r (algebra_module (r,ring_localization r s)
                               (ring_fractionate r s),
                           M:B group#(A->B->B))
                          (ring_1 (ring_localization r s))) b`]
   MODULE_BASIS_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[PAIR; SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
                 `module_localization r s (M:B group#(A->B->B))`]
    MODULE_1_SMUL_GEN) THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:B) IN group_carrier(FST(M:B group#(A->B->B))) /\
    y IN group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_1; MODULE_FRACTIONATE_IN_CARRIER]);;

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
  MP_TAC(ISPECL
   [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
    `module_localization r s (N:C group#(A->C->C))`;
    `module_fractionate r s (N:C group#(A->C->C)) o (u:B->C)`]
   MODULE_LOCALIZATION_UNIVERSAL) THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION; o_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `N:C group#(A->C->C)` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FRACTIONATE];
    DISCH_THEN(MP_TAC o SELECT_RULE)] THEN
  ABBREV_TAC
   `g = @g. module_homomorphism (ring_localization r s)
              (module_localization r s M,
               module_localization r s (N:C group#(A->C->C))) g /\
            !x. x IN group_carrier(FST(M:B group#(A->B->B)))
                ==> g(module_fractionate r s M x) =
                    module_fractionate r s N ((u:B->C) x)` THEN
  STRIP_TAC THEN REWRITE_TAC[module_localization_map] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RESTRICTION;
               MODULE_MODULE_LOCALIZATION] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(u:B->C) x IN group_carrier(FST(N:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> concl th =
        `module_homomorphism r (M:B group#(A->B->B),N:C group#(A->C->C))
                             (u:B->C)`)) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED; MODULE_LOCALEQUIV_IN_CARRIER;
               MODULE_LOCALEQUIV_SPLIT] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
    [module_homomorphism] o
    check (fun th -> free_in `g:(B#A->bool)->(C#A->bool)` (concl th) &&
                     not (is_forall(concl th)))) THEN
  ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER; RING_LOCALEQUIV_IN_CARRIER;
               RING_1; RING_MULTSYS]);;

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
(* Exactness: localization preserves injections, surjections, exactness,     *)
(* short exact sequences and isomorphisms.                                   *)
(* ------------------------------------------------------------------------- *)

let MODULE_MONOMORPHISM_MODULE_LOCALIZATION_MAP = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        ring_multsys r s /\ module r M /\ module r N /\
        module_monomorphism r (M,N) u
        ==> module_monomorphism (ring_localization r s)
             (module_localization r s M,module_localization r s N)
             (module_localization_map r s (M,N) u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `u:B->C`] MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`w:B#A->bool`; `w':B#A->bool`] THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(M:B group#(A->B->B)))
        ==> (u:B->C) z IN group_carrier(FST(N:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> concl th =
        `module_homomorphism r (M:B group#(A->B->B),N:C group#(A->C->C))
                             (u:B->C)`)) THEN
    SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV] THEN
  REWRITE_TAC[module_localequiv] THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE]) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN o
    check (fun th ->
      concl th = `module (r:A ring) (M:B group#(A->B->B))`)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [module_homomorphism] o
    check (fun th -> concl th =
      `module_homomorphism r (M:B group#(A->B->B),N:C group#(A->C->C))
                           (u:B->C)`)) THEN
  ASM_SIMP_TAC[RING_MUL]);;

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
    GEN_REWRITE_RULE I [REWRITE_RULE[group_image] MODULE_EPIMORPHISM]) THEN
  REWRITE_TAC[REWRITE_RULE[group_image] MODULE_EPIMORPHISM] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `u:B->C`] MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> concl th =
        `module_homomorphism (ring_localization r s)
          (module_localization r s (M:B group#(A->B->B)),
           module_localization r s (N:C group#(A->C->C)))
          (module_localization_map r s (M,N) (u:B->C))`)) THEN
    SIMP_TAC[GROUP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`w:C#A->bool`; `y:C`; `b:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?x. x IN group_carrier(FST(M:B group#(A->B->B))) /\
                    (u:B->C) x = y`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `module_localequiv r s (M:B group#(A->B->B)) (x,b)` THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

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
  REWRITE_TAC[module_exactness] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M1:B group#(A->B->B)`;
                 `M2:C group#(A->C->C)`; `u:B->C`]
                MODULE_LOCALIZATION_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M2:C group#(A->C->C)`;
                 `M3:D group#(A->D->D)`; `v:C->D`]
                MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(M1:B group#(A->B->B)))
         ==> (u:B->C) x IN group_carrier(FST(M2:C group#(A->C->C)))) /\
    (!y. y IN group_carrier(FST M2)
         ==> (v:C->D) y IN group_carrier(FST(M3:D group#(A->D->D)))) /\
    (!x. x IN group_carrier(FST M1) ==> v(u x) = group_id(FST M3)) /\
    (!y. y IN group_carrier(FST M2) /\ v y = group_id(FST M3)
         ==> ?x. x IN group_carrier(FST M1) /\ u x = y)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_image (FST(M1:B group#(A->B->B)),FST(M2:C group#(A->C->C)))
                  (u:B->C) =
      group_kernel (FST M2,FST(M3:D group#(A->D->D))) (v:C->D)` THEN
    REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_IMAGE;
                IN_ELIM_THM] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> can (term_match []
        `module_homomorphism (r:A ring) (X,Y) (f:P->Q)`) (concl th)))) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_image; group_kernel] THEN
  GEN_REWRITE_TAC I [GSYM SUBSET_ANTISYM_EQ] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN o
    check (fun th ->
      concl th = `module (r:A ring) (M2:C group#(A->C->C))`)) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`w1:B#A->bool`; `x:B`; `a:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MODULE_LOCALEQUIV_IN_CARRIER; GROUP_ID;
                 MODULE_LOCALEQUIV_EQ_0] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_1 r:A` THEN ASM_SIMP_TAC[RING_MULTSYS] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M3:D group#(A->D->D))`;
                   `SND(M3:D group#(A->D->D))`] MODULE_SMUL_ID) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[RING_MULTSYS];
    ALL_TAC] THEN
  X_GEN_TAC `w:C#A->bool` THEN REWRITE_TAC[IN_IMAGE] THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`y:C`; `b:A`] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in
    `group_id(FST(module_localization r s (M3:D group#(A->D->D))))` o
    concl)) THEN
  ASM_SIMP_TAC[MODULE_LOCALEQUIV_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [module_homomorphism] o
    check (fun th -> concl th =
      `module_homomorphism r (M2:C group#(A->C->C),M3:D group#(A->D->D))
                           (v:C->D)`)) THEN
  SUBGOAL_THEN
   `?x. x IN group_carrier(FST(M1:B group#(A->B->B))) /\
        (u:B->C) x = SND (M2:C group#(A->C->C)) t y`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `group_id(FST(M3:D group#(A->D->D)))`)) (concl th) &&
      is_forall(concl th) &&
      is_exists(rand(snd(strip_forall(concl th)))))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `module_localequiv r s (M1:B group#(A->B->B))
                (x,ring_mul r t b)` THEN
  ASM_SIMP_TAC[RING_MULTSYS] THEN
  CONJ_TAC THENL [MODULE_LOCALEQUIV_EQ_TAC; ASM_MESON_TAC[RING_MULTSYS]]);;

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
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
                MODULE_PROD_MODULE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`;
                 `prod_module (M:B group#(A->B->B)) (N:C group#(A->C->C))`;
                 `M:B group#(A->B->B)`; `FST:B#C->B`]
                MODULE_LOCALIZATION_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`;
                 `prod_module (M:B group#(A->B->B)) (N:C group#(A->C->C))`;
                 `N:C group#(A->C->C)`; `SND:B#C->C`]
                MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM;
               MODULE_MODULE_LOCALIZATION;
               MODULE_PROD_MODULE] THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`ring_localization r (s:A->bool)`;
      `module_localization r s (prod_module (M:B group#(A->B->B))
                                            (N:C group#(A->C->C)))`;
      `module_localization r s (M:B group#(A->B->B))`;
      `module_localization r s (N:C group#(A->C->C))`;
      `module_localization_map r s
        (prod_module (M:B group#(A->B->B)) (N:C group#(A->C->C)),M) FST`;
      `module_localization_map r s
        (prod_module (M:B group#(A->B->B)) (N:C group#(A->C->C)),N) SND`]
     MODULE_HOMOMORPHISM_PAIRED) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th])] THEN
  SUBGOAL_THEN
   `group_carrier(FST(prod_module
       (module_localization r s (M:B group#(A->B->B)))
       (module_localization r s (N:C group#(A->C->C))))) =
    group_carrier(FST(module_localization r s M)) CROSS
    group_carrier(FST(module_localization r s N))`
  SUBST1_TAC THENL [REWRITE_TAC[prod_module; PROD_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(prod_module (M:B group#(A->B->B))
                                  (N:C group#(A->C->C)))) =
    group_carrier(FST M) CROSS group_carrier(FST N) /\
    !a x y. SND(prod_module M N) a (x,y) = SND M a x,SND N a y`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[prod_module; PROD_GROUP]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN o
    check (fun th ->
      concl th = `module (r:A ring) (M:B group#(A->B->B))`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN o
    check (fun th ->
      concl th = `module (r:A ring) (N:C group#(A->C->C))`)) THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC I [GSYM SUBSET_ANTISYM_EQ] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `w:(B#C)#A->bool` THEN DISCH_TAC THEN CONJ_TAC THEN
      FIRST_ASSUM(fun th ->
        MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism]
          (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th))) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC);
      MAP_EVERY X_GEN_TAC [`w1:B#A->bool`; `w2:C#A->bool`] THEN
      ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))
        (X_CHOOSE_THEN `y:C` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `module_localequiv r s (prod_module (M:B group#(A->B->B))
                                           (N:C group#(A->C->C)))
                   ((SND M b x,SND N a y),ring_mul r a b)` THEN
      ASM_SIMP_TAC[MODULE_LOCALEQUIV_IN_CARRIER; IN_CROSS; RING_MULTSYS;
                   PAIR_EQ] THEN
      CONJ_TAC THEN MODULE_LOCALEQUIV_EQ_TAC];
    MAP_EVERY X_GEN_TAC [`w:(B#C)#A->bool`; `w':(B#C)#A->bool`] THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; EXISTS_PAIR_THM; IN_CROSS] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:C` (X_CHOOSE_THEN `a:A`
        STRIP_ASSUME_TAC)))
      (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `x':B` (X_CHOOSE_THEN `y':C` (X_CHOOSE_THEN `a':A`
          STRIP_ASSUME_TAC)))
        MP_TAC)) THEN
    ASM_SIMP_TAC[PAIR_EQ; IN_CROSS] THEN
    ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV; IN_CROSS] THEN
    REWRITE_TAC[module_localequiv] THEN
    ASM_SIMP_TAC[IN_CROSS; PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `t1:A` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `t2:A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `ring_mul r t1 (t2:A)` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `SND (N:C group#(A->C->C)) t1` o
      check (free_in `t2:A` o concl) o check (is_eq o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `SND (M:B group#(A->B->B)) t2` o
      check (free_in `t1:A` o concl) o check (is_eq o concl)) THEN
    MODULE_NORM_TAC[]]);;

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
  SUBGOAL_THEN `module r (module_on (M:B group#(A->B->B)) n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_MODULE_ON]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(FST(module_on (M:B group#(A->B->B)) n)) = n`
  ASSUME_TAC THENL [ASM_MESON_TAC[CARRIER_MODULE_ON_SUBMODULE]; ALL_TAC] THEN
  REWRITE_TAC[group_image] THEN ASM_SIMP_TAC[MODULE_LOCALIZATION] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`;
                 `module_on (M:B group#(A->B->B)) n`;
                 `M:B group#(A->B->B)`; `\x:B. x`]
    MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MESON_TAC[MODULE_MONOMORPHISM_INCLUSION;
              MODULE_MONOMORPHISM_IMP_HOMOMORPHISM];
    DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

let SUBMODULE_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)) n.
        ring_multsys r s /\ module r M /\ submodule r M n
        ==> submodule (ring_localization r s) (module_localization r s M)
              {module_localequiv r s M (x,a) | x,a | x IN n /\ a IN s}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`; `n:B->bool`]
    GROUP_IMAGE_MODULE_LOCALIZATION_MAP_INCLUSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `module r (module_on (M:B group#(A->B->B)) n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_MODULE_ON]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_localization r (s:A->bool)`;
    `FST(module_localization r s (module_on (M:B group#(A->B->B)) n))`;
    `SND(module_localization r s (module_on (M:B group#(A->B->B)) n))`;
    `FST(module_localization r s (M:B group#(A->B->B)))`;
    `SND(module_localization r s (M:B group#(A->B->B)))`;
    `module_localization_map r s
      (module_on (M:B group#(A->B->B)) n,M) (\x. x)`]
   SUBMODULE_GROUP_IMAGE) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`;
                 `module_on (M:B group#(A->B->B)) n`;
                 `M:B group#(A->B->B)`; `\x:B. x`]
    MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MESON_TAC[MODULE_MONOMORPHISM_INCLUSION;
              MODULE_MONOMORPHISM_IMP_HOMOMORPHISM];
    SIMP_TAC[]]);;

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
   [ASM_REWRITE_TAC[module_on] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`; `n:B->bool`]
                  SHORT_EXACT_MODULE_SEQUENCE_SUBMODULE) THEN
    ASM_REWRITE_TAC[PAIR];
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
  MP_TAC(ISPECL
   [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `FST(restrict_scalars (ring_fractionate r s)
          (module_localization r s (M:B group#(A->B->B))))`;
    `SND(restrict_scalars (ring_fractionate r s)
          (module_localization r s (M:B group#(A->B->B))))`;
    `module_fractionate r s (M:B group#(A->B->B))`;
    `n:(B#A->bool)->bool`]
   SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FRACTIONATE] THEN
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
   [MP_TAC(ISPECL
     [`ring_localization r (s:A->bool)`;
      `FST(module_localization r s (M:B group#(A->B->B)))`;
      `SND(module_localization r s (M:B group#(A->B->B)))`;
      `IMAGE (module_fractionate r s (M:B group#(A->B->B))) b`;
      `n:(B#A->bool)->bool`] MODULE_SPAN_MINIMAL) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `n:(B#A->bool)->bool`]
    SUBMODULE_MODULE_LOCALIZATION_EXTENSION_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `a:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x IN group_carrier(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_LOCALEQUIV_SPLIT] THEN
  MP_TAC(ISPECL
   [`ring_localization r (s:A->bool)`;
    `module_localization r s (M:B group#(A->B->B))`;
    `IMAGE (module_fractionate r s (M:B group#(A->B->B))) b`]
   SUBMODULE_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[submodule] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER; RING_1] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_localization r (s:A->bool)`;
    `ring_fractionate r (s:A->bool)`;
    `module_localization r s (M:B group#(A->B->B))`;
    `IMAGE (module_fractionate r s (M:B group#(A->B->B))) b`]
   MODULE_SPAN_RESTRICT_SCALARS_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE `(x:C) IN t ==> t SUBSET u ==> x IN u`) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`;
    `restrict_scalars (ring_fractionate r s)
      (module_localization r s (M:B group#(A->B->B)))`;
    `module_fractionate r s (M:B group#(A->B->B))`; `b:B->bool`]
   MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Localization and tensor products. First, fractions x/a and y/b with       *)
(* b x = a y are equal, and (x,y) |-> (x/1) (x) (y/1) is a bilinear map over *)
(* r into S^-1 M (x)_{S^-1 r} S^-1 N.                                        *)
(* ------------------------------------------------------------------------- *)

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
  let lemma1 = prove
   (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)).
          ring_multsys r s /\ module r M /\ module r N
          ==> ?f. !x a y b. x IN group_carrier(FST M) /\ a IN s /\
                            y IN group_carrier(FST N) /\ b IN s
                            ==> f (module_localequiv r s M (x,a))
                                  (module_localequiv r s N (y,b)) =
                                module_localequiv r s (tensor_module r (M,N))
                                 (pure_tensor r (M,N) x y,ring_mul r a b)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\(p:B#A) (q:C#A).
          FST p IN group_carrier(FST(M:B group#(A->B->B))) /\ SND p IN s /\
          FST q IN group_carrier(FST(N:C group#(A->C->C))) /\ SND q IN s`;
      `\(p:B#A) (q:C#A).
          module_localequiv r s
           (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))
           (pure_tensor r (M,N) (FST p) (FST q),ring_mul r (SND p) (SND q))`;
      `module_localequiv r s (M:B group#(A->B->B))`;
      `module_localequiv r s (N:C group#(A->C->C))`]
     FUNCTION_FACTORS_LEFT_GEN_2) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    MAP_EVERY X_GEN_TAC
     [`x:B`; `a:A`; `x':B`; `a':A`; `y:C`; `b:A`; `y':C`; `b':A`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
      MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
                  PURE_TENSOR_BILINEAR_GEN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl) o
      check (free_in `module_localequiv:A ring->(A->bool)->
        B group#(A->B->B)->B#A->B#A->bool` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl) o
      check (free_in `module_localequiv:A ring->(A->bool)->
        C group#(A->C->C)->C#A->C#A->bool` o concl))) THEN
    ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV; RING_MULTSYS;
                 MODULE_TENSOR_MODULE] THEN
    REWRITE_TAC[module_localequiv] THEN
    ASM_SIMP_TAC[RING_MULTSYS; MODULE_TENSOR_MODULE] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul r u (v:A)` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM
       `\z. pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C))
              (SND M (ring_mul r u a) x') z` o
      check (free_in `v:A` o concl) o check (is_eq o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM
       `\w. pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) w
              (SND N (ring_mul r v b') y)` o
      check (free_in `u:A` o concl) o check (is_eq o concl)) THEN
    REWRITE_TAC[] THEN
    ASSUME_TAC(ISPECL
     [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
     MODULE_TENSOR_MODULE) THEN
    MODULE_NORM_TAC[])
  and lemma2 = prove
   (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
          ring_multsys r s /\ module r M /\ module r N /\
          (!x a y b. x IN group_carrier(FST M) /\ a IN s /\
                     y IN group_carrier(FST N) /\ b IN s
                     ==> f (module_localequiv r s M (x,a))
                           (module_localequiv r s N (y,b)) =
                         module_localequiv r s (tensor_module r (M,N))
                          (pure_tensor r (M,N) x y,ring_mul r a b))
          ==> module_bilinear (ring_localization r s)
               (module_localization r s M,module_localization r s N,
                module_localization r s (tensor_module r (M,N))) f`,
    REPEAT STRIP_TAC THEN
    ASSUME_TAC(ISPECL
     [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
     MODULE_TENSOR_MODULE) THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
                  PURE_TENSOR_BILINEAR_GEN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                  MODULE_LOCALIZATION) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:C group#(A->C->C)`]
                  MODULE_LOCALIZATION) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`;
                   `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`]
                  MODULE_LOCALIZATION) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[MODULE_BILINEAR_GEN] THEN
    ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER] THEN
    REWRITE_TAC[RIGHT_FORALL_IMP_THM; IMP_CONJ; FORALL_IN_GSPEC] THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
      MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL [`r:A ring`; t] MODULE_SMUL_GEN))
     [`M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
      `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    REPEAT(CONJ_TAC ORELSE GEN_TAC ORELSE DISCH_TAC) THEN
    MODULE_PLAIN_DEEP_ASM_SIMP_TAC[GROUP_MUL; RING_MUL; RING_MULTSYS;
                                   RING_ADD; RING_1] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST
     [MATCH_MP_TAC MODULE_LOCALEQUIV_EQ_CROSS THEN
      MODULE_PLAIN_DEEP_ASM_SIMP_TAC
       [GROUP_MUL; RING_MUL; RING_MULTSYS; RING_ADD; RING_1;
        MODULE_TENSOR_MODULE] THEN
      MODULE_NORM_TAC[];
      ASM_SMT_TAC[GROUP_MUL; RING_MUL; RING_MULTSYS]]) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  ASSUME_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
                    MODULE_TENSOR_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                MODULE_MODULE_LOCALIZATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:C group#(A->C->C)`]
                MODULE_MODULE_LOCALIZATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`;
                 `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`]
                MODULE_MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASSUME_TAC(ISPECL [`ring_localization r (s:A->bool)`;
                     `module_localization r s (M:B group#(A->B->B))`;
                     `module_localization r s (N:C group#(A->C->C))`]
                    MODULE_TENSOR_MODULE) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_localization r (s:A->bool)`;
    `ring_fractionate r (s:A->bool)`;
    `FST(tensor_module (ring_localization r s)
          (module_localization r s (M:B group#(A->B->B)),
           module_localization r s (N:C group#(A->C->C))))`;
    `SND(tensor_module (ring_localization r s)
          (module_localization r s (M:B group#(A->B->B)),
           module_localization r s (N:C group#(A->C->C))))`]
   MODULE_RESTRICT_SCALARS) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_localization r (s:A->bool)`;
    `ring_fractionate r (s:A->bool)`;
    `FST(module_localization r s
          (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))))`;
    `SND(module_localization r s
          (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))))`]
   MODULE_RESTRICT_SCALARS) THEN
  ASM_REWRITE_TAC[PAIR] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`]
                MODULE_BILINEAR_TENSOR_FRACTIONATE) THEN
  ASM_REWRITE_TAC[restrict_scalars] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `(FST(tensor_module (ring_localization r s)
          (module_localization r s (M:B group#(A->B->B)),
           module_localization r s (N:C group#(A->C->C)))),
      \c. SND(tensor_module (ring_localization r s)
                (module_localization r s M,module_localization r s N))
             (ring_fractionate r s c))`;
    `\x y. pure_tensor (ring_localization r s)
             (module_localization r s (M:B group#(A->B->B)),
              module_localization r s (N:C group#(A->C->C)))
             (module_fractionate r s M x) (module_fractionate r s N y)`]
   TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f0 = tensor_lift r (M:B group#(A->B->B),N:C group#(A->C->C))
          (FST(tensor_module (ring_localization r s)
                (module_localization r s M,module_localization r s N)),
           \c. SND(tensor_module (ring_localization r s)
                     (module_localization r s M,module_localization r s N))
                  (ring_fractionate r s c))
          (\x y. pure_tensor (ring_localization r s)
                   (module_localization r s M,module_localization r s N)
                   (module_fractionate r s M x)
                   (module_fractionate r s N y))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:A->bool`;
    `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    `tensor_module (ring_localization r s)
      (module_localization r s (M:B group#(A->B->B)),
       module_localization r s (N:C group#(A->C->C)))`;
    `f0:((B#C->A)->bool)->
        ((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)`]
   MODULE_LOCALIZATION_UNIVERSAL) THEN
  ASM_REWRITE_TAC[restrict_scalars] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `fwd:(((B#C->A)->bool)#A->bool)->
        ((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)`
   STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`] lemma1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `q:(B#A->bool)->(C#A->bool)->((B#C->A)->bool)#A->bool`) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `q:(B#A->bool)->(C#A->bool)->((B#C->A)->bool)#A->bool`] lemma2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_localization r (s:A->bool)`;
    `module_localization r s (M:B group#(A->B->B))`;
    `module_localization r s (N:C group#(A->C->C))`;
    `module_localization r s
      (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`;
    `q:(B#A->bool)->(C#A->bool)->((B#C->A)->bool)#A->bool`]
   TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `bwd = tensor_lift (ring_localization r s)
           (module_localization r s (M:B group#(A->B->B)),
            module_localization r s (N:C group#(A->C->C)))
           (module_localization r s (tensor_module r (M,N)))
           (q:(B#A->bool)->(C#A->bool)->((B#C->A)->bool)#A->bool)` THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `fwd:(((B#C->A)->bool)#A->bool)->
        ((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)` THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[PURE_TENSOR_BILINEAR_GEN]] THEN
  MP_TAC(ISPECL
   [`ring_localization r (s:A->bool)`;
    `module_localization r s
      (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`;
    `tensor_module (ring_localization r s)
      (module_localization r s (M:B group#(A->B->B)),
       module_localization r s (N:C group#(A->C->C)))`;
    `fwd:(((B#C->A)->bool)#A->bool)->
        ((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)`;
    `bwd:((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)->
         (((B#C->A)->bool)#A->bool)`]
   MODULE_ISOMORPHISMS_IMP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[module_isomorphisms] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `s:A->bool`;
        `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
        `module_localization r s
          (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`;
        `(bwd:((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)->
              (((B#C->A)->bool)#A->bool)) o
         (fwd:(((B#C->A)->bool)#A->bool)->
              ((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool))`;
        `\v:((B#C->A)->bool)#A->bool. v`]
       MODULE_HOMOMORPHISMS_EQ_FROM_MODULE_LOCALIZATION) THEN
      ASM_REWRITE_TAC[o_THM; MODULE_HOMOMORPHISM_ID] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC
         `tensor_module (ring_localization r s)
           (module_localization r s (M:B group#(A->B->B)),
            module_localization r s (N:C group#(A->C->C)))` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
        `(FST(module_localization r s
               (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))),
          \c. SND(module_localization r s (tensor_module r (M,N)))
                 (ring_fractionate r s c))`;
        `(bwd:((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)->
              (((B#C->A)->bool)#A->bool)) o
         (f0:((B#C->A)->bool)->
             ((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool))`;
        `module_fractionate r s
          (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`]
       MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN) THEN
      ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC
         `(FST(tensor_module (ring_localization r s)
                (module_localization r s (M:B group#(A->B->B)),
                 module_localization r s (N:C group#(A->C->C)))),
           \c. SND(tensor_module (ring_localization r s)
                     (module_localization r s M,module_localization r s N))
                  (ring_fractionate r s c))` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`r:A ring`; `ring_localization r (s:A->bool)`;
          `ring_fractionate r (s:A->bool)`;
          `FST(tensor_module (ring_localization r s)
                (module_localization r s (M:B group#(A->B->B)),
                 module_localization r s (N:C group#(A->C->C))))`;
          `SND(tensor_module (ring_localization r s)
                (module_localization r s (M:B group#(A->B->B)),
                 module_localization r s (N:C group#(A->C->C))))`;
          `FST(module_localization r s
                (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))))`;
          `SND(module_localization r s
                (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))))`;
          `bwd:((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)->
               (((B#C->A)->bool)#A->bool)`]
         MODULE_HOMOMORPHISM_RESTRICT_SCALARS) THEN
        ASM_REWRITE_TAC[PAIR];
        ASM_SIMP_TAC[REWRITE_RULE[restrict_scalars]
                      MODULE_HOMOMORPHISM_FRACTIONATE];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER; module_fractionate;
                   RING_MULTSYS; RING_MUL_LID; RING_1] THEN
      ASM_SIMP_TAC[MODULE_LOCALEQUIV_IN_CARRIER; RING_MULTSYS; RING_MUL_LID;
                   RING_1];
      MP_TAC(ISPECL
       [`ring_localization r (s:A->bool)`;
        `module_localization r s (M:B group#(A->B->B))`;
        `module_localization r s (N:C group#(A->C->C))`;
        `tensor_module (ring_localization r s)
          (module_localization r s (M:B group#(A->B->B)),
           module_localization r s (N:C group#(A->C->C)))`;
        `(fwd:(((B#C->A)->bool)#A->bool)->
              ((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)) o
         (bwd:((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)->
              (((B#C->A)->bool)#A->bool))`;
        `\z:(((B#A->bool)#(C#A->bool))->(A#A->bool))->bool. z`]
       MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN) THEN
      ASM_REWRITE_TAC[o_THM; MODULE_HOMOMORPHISM_ID] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC
         `module_localization r s
           (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`w:B#A->bool`; `z:C#A->bool`] THEN
      ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))
       (X_CHOOSE_THEN `y:C` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                     `x:B`; `a:A`] MODULE_LOCALEQUIV_SPLIT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:C group#(A->C->C)`;
                     `y:C`; `b:A`] MODULE_LOCALEQUIV_SPLIT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `s:A->bool`;
                     `tensor_module r (M:B group#(A->B->B),
                                       N:C group#(A->C->C))`;
                     `pure_tensor r (M:B group#(A->B->B),
                                       N:C group#(A->C->C)) x y`;
                     `ring_mul r a (b:A)`] MODULE_LOCALEQUIV_SPLIT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[PURE_TENSOR_BILINEAR_GEN; RING_MULTSYS];
        DISCH_THEN SUBST1_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [module_homomorphism] o
        check (fun th -> can (term_match []
          `module_homomorphism (ring_localization (r:A ring) s)
            (module_localization r s
              (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))),
             tensor_module (ring_localization r s)
              (module_localization r s M,module_localization r s N))
            (fwd:(((B#C->A)->bool)#A->bool)->
                 ((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool))`)
             (concl th))) THEN
      MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
                     `module_localization r s (M:B group#(A->B->B))`;
                     `module_localization r s (N:C group#(A->C->C))`]
                    PURE_TENSOR_BILINEAR_GEN) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
         `tensor_module (ring_localization r s)
           (module_localization r s (M:B group#(A->B->B)),
            module_localization r s (N:C group#(A->C->C)))`]
        MODULE_MUL_SMUL_GEN) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER; MODULE_FRACTIONATE_IN_CARRIER;
                   RING_1; RING_MULTSYS; PURE_TENSOR_BILINEAR_GEN;
                   MODULE_TENSOR_MODULE; RING_LOCALIZATION_MUL] THEN
      SUBGOAL_THEN
       `ring_localequiv r s (ring_1 r,ring_mul r a b) =
        ring_mul (ring_localization r s)
          (ring_localequiv r s (ring_1 r,a))
          (ring_localequiv (r:A ring) s (ring_1 r,b))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_LOCALIZATION_MUL; RING_1; RING_MUL_LID];
        ALL_TAC] THEN
      MODULE_PLAIN_DEEP_ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER;
                                     MODULE_FRACTIONATE_IN_CARRIER; RING_1;
                                     RING_MULTSYS; PURE_TENSOR_BILINEAR_GEN;
                                     MODULE_TENSOR_MODULE; RING_MUL] THEN
      MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
                     `module_localization r s (M:B group#(A->B->B))`]
                    MODULE_SMUL_GEN) THEN
      MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
                     `module_localization r s (N:C group#(A->C->C))`]
                    MODULE_SMUL_GEN) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      MODULE_PLAIN_DEEP_ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER;
                                     MODULE_FRACTIONATE_IN_CARRIER; RING_1;
                                     RING_MULTSYS; PURE_TENSOR_BILINEAR_GEN;
                                     MODULE_TENSOR_MODULE; RING_MUL]];
    SIMP_TAC[]]);;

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
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G1:B group`; `e1:A->B->B`;
    `G2:C group`; `e2:A->C->C`; `u:B->C`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [module_monomorphism]) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_localization r (s:A->bool)`;
                 `ring_fractionate r (s:A->bool)`; `G1:B group`;
                 `e1:A->B->B`; `G2:C group`; `e2:A->C->C`; `u:B->C`]
                BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G1:B group,e1:A->B->B)`]
                MODULE_ISOMORPHISM_BASE_CHANGE_LOCALIZATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G2:C group,e2:A->C->C)`]
                MODULE_ISOMORPHISM_BASE_CHANGE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `k2:(((A#A->bool)#C->A)->bool)->(C#A->bool)` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `k1:(((A#A->bool)#B->A)->bool)->(B#A->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G1:B group,e1:A->B->B)`;
                 `(G2:C group,e2:A->C->C)`; `u:B->C`]
                MODULE_MONOMORPHISM_MODULE_LOCALIZATION_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G1:B group,e1:A->B->B)`;
                 `(G2:C group,e2:A->C->C)`; `u:B->C`]
                MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[FST] THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    ASSUME_TAC(MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM th) THEN
    ASSUME_TAC(MATCH_MP MODULE_ISOMORPHISM_IMP_MONOMORPHISM th))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G1:B group,e1:A->B->B)`]
                MODULE_MODULE_LOCALIZATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G2:C group,e2:A->C->C)`]
                MODULE_MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`ring_localization r (s:A->bool)`; t] MODULE_1_SMUL_GEN))
   [`module_localization r s (G1:B group,e1:A->B->B)`;
    `module_localization r s (G2:C group,e2:A->C->C)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G1 ==> (u:B->C) x IN group_carrier G2`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM o
      check (fun th -> concl th =
        `module_homomorphism r ((G1:B group,e1:A->B->B),
                                (G2:C group,e2:A->C->C)) (u:B->C)`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(base_change_module
          (r,ring_localization r s) (ring_fractionate r s)
          (G1:B group,e1:A->B->B)))
        ==> (k2:(((A#A->bool)#C->A)->bool)->(C#A->bool))
             (base_change_map (r,ring_localization r s)
               (ring_fractionate r s) ((G1,e1),(G2:C group,e2:A->C->C)) u z) =
            module_localization_map r s ((G1,e1),(G2,e2)) u
             ((k1:(((A#A->bool)#B->A)->bool)->(B#A->bool)) z)`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `ring_localization r (s:A->bool)`;
      `ring_fractionate r (s:A->bool)`; `G1:B group`; `e1:A->B->B`;
      `FST(module_localization r s (G2:C group,e2:A->C->C))`;
      `SND(module_localization r s (G2:C group,e2:A->C->C))`;
      `(k2:(((A#A->bool)#C->A)->bool)->(C#A->bool)) o
       base_change_map (r,ring_localization r s) (ring_fractionate r s)
         ((G1:B group,e1:A->B->B),(G2:C group,e2:A->C->C)) u`;
      `module_localization_map r s
         ((G1:B group,e1:A->B->B),(G2:C group,e2:A->C->C)) u o
       (k1:(((A#A->bool)#B->A)->bool)->(B#A->bool))`]
     MODULE_HOMOMORPHISMS_EQ_FROM_BASE_CHANGE_MODULE) THEN
    ASM_REWRITE_TAC[PAIR; o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `base_change_module (r,ring_localization r s) (ring_fractionate r s)
                           (G2:C group,e2:A->C->C)` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `module_localization r s (G1:B group,e1:A->B->B)` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_1; MODULE_FRACTIONATE_IN_CARRIER] THEN
      ASM_SIMP_TAC[module_fractionate; RING_MULTSYS]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`z:((A#A->bool)#B->A)->bool`; `z':((A#A->bool)#B->A)->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE] o
    check (fun th ->
      rand(concl th) = `k1:(((A#A->bool)#B->A)->bool)->(B#A->bool)`)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE] o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "module_localization_map")) (concl th))) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
     (check (fun th -> rand(concl th) =
        `k1:(((A#A->bool)#B->A)->bool)->(B#A->bool)`) th)]) THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `z:((A#A->bool)#B->A)->bool` th) THEN
    MP_TAC(SPEC `z':((A#A->bool)#B->A)->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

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
(* every m.                                                                  *)
(* ------------------------------------------------------------------------- *)

let MODULE_EQ_0_LOCALIZATIONS = prove
 (`!r (M:B group#(A->B->B)) x.
        module r M /\ x IN group_carrier(FST M)
        ==> (x = group_id(FST M) <=>
             !m. maximal_ideal r m
                 ==> module_fractionate r (ring_carrier r DIFF m) M x =
                     group_id(FST(module_localization r
                                   (ring_carrier r DIFF m) M)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] MODULE_1_SMUL_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`] MODULE_SMUL_ID) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  EQ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_MAXIMAL_COMPLEMENT) THEN
    ASM_SIMP_TAC[MODULE_FRACTIONATE_EQ_0; GROUP_ID] THEN
    EXISTS_TAC `ring_1 r:A` THEN ASM_SIMP_TAC[IN_DIFF; RING_1] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
    SIMP_TAC[PROPER_IDEAL];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `{a | a IN ring_carrier r /\
          SND (M:B group#(A->B->B)) a x = group_id(FST M)}`]
   MAXIMAL_SUPERIDEAL_EXISTS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PROPER_IDEAL; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_1] THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                   `{group_id(FST(M:B group#(A->B->B)))}`; `x:B`]
                  RING_IDEAL_MODULE_CONDUCTOR) THEN
    REWRITE_TAC[IN_SING] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`] SUBMODULE_TRIVIAL) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_MAXIMAL_COMPLEMENT) THEN
  ASM_SIMP_TAC[MODULE_FRACTIONATE_EQ_0] THEN
  REWRITE_TAC[NOT_EXISTS_THM; IN_DIFF] THEN
  X_GEN_TAC `t:A` THEN STRIP_TAC THEN
  UNDISCH_TAC `~((t:A) IN m)` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
    check (fun th ->
      is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "SUBSET")) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

let MODULE_TRIVIAL_LOCALIZATIONS = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (trivial_group(FST M) <=>
             !m. maximal_ideal r m
                 ==> trivial_group(FST(module_localization r
                                        (ring_carrier r DIFF m) M)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[trivial_group] THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_MAXIMAL_COMPLEMENT) THEN
    MATCH_MP_TAC(SET_RULE
     `!s c:Z. c IN s /\ (!x. x IN s ==> x = c) ==> s = {c}`) THEN
    REWRITE_TAC[GROUP_ID] THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`w:B#A->bool`; `x:B`; `a:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MODULE_LOCALEQUIV_EQ_0] THEN
    EXISTS_TAC `ring_1 r:A` THEN
    REWRITE_TAC[IN_DIFF; RING_1] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
      SIMP_TAC[PROPER_IDEAL];
      SUBGOAL_THEN `x = group_id(FST(M:B group#(A->B->B)))` SUBST1_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                     `SND(M:B group#(A->B->B))`] MODULE_SMUL_ID) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[RING_1]];
    DISCH_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `!s c:Z. c IN s /\ (!x. x IN s ==> x = c) ==> s = {c}`) THEN
    REWRITE_TAC[GROUP_ID] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `x:B`]
                  MODULE_EQ_0_LOCALIZATIONS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_MAXIMAL_COMPLEMENT) THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF (m:A->bool)`;
                   `M:B group#(A->B->B)`; `x:B`]
                  MODULE_FRACTIONATE_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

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
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> concl th =
      `module_homomorphism r (M:B group#(A->B->B),N:C group#(A->C->C))
                           (u:B->C)`)) THEN
  SUBGOAL_THEN `group_div (FST M) x y = group_id(FST(M:B group#(A->B->B)))`
  MP_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[GROUP_DIV_EQ_ID]] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                 `group_div (FST(M:B group#(A->B->B))) x y`]
                MODULE_EQ_0_LOCALIZATIONS) THEN
  ASM_SIMP_TAC[GROUP_DIV] THEN DISCH_THEN(K ALL_TAC) THEN
  X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_MAXIMAL_COMPLEMENT) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:A->bool`) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF (m:A->bool)`;
                 `M:B group#(A->B->B)`; `N:C group#(A->C->C)`; `u:B->C`]
                MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER; GROUP_ID; GROUP_DIV] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism] o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> can (find_term ((=)
      `module_localization_map r (ring_carrier r DIFF (m:A->bool))
          (M:B group#(A->B->B),N:C group#(A->C->C)) (u:B->C)`)) (concl th) &&
      not(is_forall(concl th)))) THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> concl th =
      `group_homomorphism (FST(M:B group#(A->B->B)),FST(N:C group#(A->C->C)))
                          (u:B->C)`)) THEN
  ASM_SIMP_TAC[module_fractionate; RING_MULTSYS; GROUP_DIV; GROUP_DIV_REFL;
               MODULE_LOCALIZATION]);;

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
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> concl th =
      `module_homomorphism r (M:B group#(A->B->B),N:C group#(A->C->C))
                           (u:B->C)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [module_homomorphism] o
    check (fun th -> concl th =
      `module_homomorphism r (M:B group#(A->B->B),N:C group#(A->C->C))
                           (u:B->C)`)) THEN
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> concl th =
        `group_homomorphism (FST(M:B group#(A->B->B)),
                             FST(N:C group#(A->C->C))) (u:B->C)`)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`; `FST(N:C group#(A->C->C))`;
                 `SND(N:C group#(A->C->C))`; `u:B->C`]
                SUBMODULE_GROUP_IMAGE) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`;
                 `group_image (FST(M:B group#(A->B->B)),
                               FST(N:C group#(A->C->C))) (u:B->C)`;
                 `y:C`] RING_IDEAL_MODULE_CONDUCTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`] MODULE_1_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `ring_1 r IN
    {a | a IN ring_carrier r /\
         SND (N:C group#(A->C->C)) a y IN
         group_image (FST(M:B group#(A->B->B)),FST N) (u:B->C)}`
  THENL
   [POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[IN_ELIM_THM; group_image];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `{a | a IN ring_carrier r /\
          SND (N:C group#(A->C->C)) a y IN
          group_image (FST(M:B group#(A->B->B)),FST N) (u:B->C)}`]
   MAXIMAL_SUPERIDEAL_EXISTS) THEN
  ASM_REWRITE_TAC[PROPER_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:A->bool` o check (is_forall o concl) o
    check (free_in `module_localization_map:A ring->(A->bool)->
                      (B group#(A->B->B))#(C group#(A->C->C))->(B->C)->
                      (B#A->bool)->(C#A->bool)` o concl)) THEN
  ASM_REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_MAXIMAL_COMPLEMENT) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF (m:A->bool)`;
                 `M:B group#(A->B->B)`; `N:C group#(A->C->C)`; `u:B->C`]
                MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_fractionate r (ring_carrier r DIFF m) (N:C group#(A->C->C)) y IN
    IMAGE (module_localization_map r (ring_carrier r DIFF m)
            (M:B group#(A->B->B),N) (u:B->C))
          (group_carrier(FST(module_localization r (ring_carrier r DIFF m)
                              M)))`
  MP_TAC THENL [ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B#A->bool` (CONJUNCTS_THEN2 MP_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `t:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:B->C) x IN group_carrier(FST(N:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> concl th =
        `group_homomorphism (FST(M:B group#(A->B->B)),
                             FST(N:C group#(A->C->C))) (u:B->C)`)) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[module_fractionate; RING_MULTSYS] THEN
  ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV; RING_MULTSYS] THEN
  REWRITE_TAC[module_localequiv] THEN ASM_SIMP_TAC[RING_MULTSYS] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  REWRITE_TAC[prime_ideal] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:A`; `t:A`] o CONJUNCT2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_DIFF]) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
    check (fun th ->
      is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "SUBSET")) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; RING_MUL; group_image] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `SND (M:B group#(A->B->B)) (ring_mul r v (ring_1 r)) x` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN o
    check (fun th ->
      concl th = `module (r:A ring) (M:B group#(A->B->B))`)) THEN
  ASM_SIMP_TAC[RING_MUL; RING_1]);;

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
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[module_exactness] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(M1:B group#(A->B->B)))
         ==> (u:B->C) x IN group_carrier(FST(M2:C group#(A->C->C)))) /\
    (!y. y IN group_carrier(FST M2)
         ==> (v:C->D) y IN group_carrier(FST(M3:D group#(A->D->D))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM(fun th ->
      MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism]
        (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th))) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN NO_TAC);
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [module_homomorphism] o
    check (fun th -> concl th =
      `module_homomorphism r (M1:B group#(A->B->B),M2:C group#(A->C->C))
                           (u:B->C)`)) THEN
  REWRITE_TAC[group_image; group_kernel] THEN
  GEN_REWRITE_TAC I [GSYM SUBSET_ANTISYM_EQ] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `M3:D group#(A->D->D)`;
                   `(v:C->D)((u:B->C) x)`] MODULE_EQ_0_LOCALIZATIONS) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_MAXIMAL_COMPLEMENT) THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF (m:A->bool)`;
                   `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`; `u:B->C`]
                  MODULE_LOCALIZATION_MAP) THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF (m:A->bool)`;
                   `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`; `v:C->D`]
                  MODULE_LOCALIZATION_MAP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:A->bool` o check (is_forall o concl) o
      check (free_in `module_exactness:(A#A->bool)ring->
         ((B#A->bool)group#((A#A->bool)->(B#A->bool)->(B#A->bool)))#
         ((C#A->bool)group#((A#A->bool)->(C#A->bool)->(C#A->bool)))#
         ((D#A->bool)group#((A#A->bool)->(D#A->bool)->(D#A->bool)))->
         ((B#A->bool)->(C#A->bool))#((C#A->bool)->(D#A->bool))->bool` o
             concl)) THEN
    ASM_REWRITE_TAC[module_exactness; group_image; group_kernel] THEN
    DISCH_THEN(MP_TAC o SPEC
     `module_localization_map r (ring_carrier r DIFF m)
        (M1:B group#(A->B->B),M2:C group#(A->C->C)) (u:B->C)
        (module_fractionate r (ring_carrier r DIFF m) M1 x)` o
      REWRITE_RULE[SUBSET] o
      MATCH_MP (SET_RULE `!s t:Z->bool. s = t ==> s SUBSET t`)) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_ELIM_THM; module_fractionate; RING_MULTSYS];
    ALL_TAC] THEN
  X_GEN_TAC `y:C` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M1:B group#(A->B->B))`;
                 `SND(M1:B group#(A->B->B))`; `FST(M2:C group#(A->C->C))`;
                 `SND(M2:C group#(A->C->C))`; `u:B->C`]
                SUBMODULE_GROUP_IMAGE) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M2:C group#(A->C->C)`;
                 `group_image (FST(M1:B group#(A->B->B)),
                               FST(M2:C group#(A->C->C))) (u:B->C)`;
                 `y:C`] RING_IDEAL_MODULE_CONDUCTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M2:C group#(A->C->C)`] MODULE_1_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `ring_1 r IN
    {a | a IN ring_carrier r /\
         SND (M2:C group#(A->C->C)) a y IN
         group_image (FST(M1:B group#(A->B->B)),FST M2) (u:B->C)}`
  THENL
   [POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[IN_ELIM_THM; group_image];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `{a | a IN ring_carrier r /\
          SND (M2:C group#(A->C->C)) a y IN
          group_image (FST(M1:B group#(A->B->B)),FST M2) (u:B->C)}`]
   MAXIMAL_SUPERIDEAL_EXISTS) THEN
  ASM_REWRITE_TAC[PROPER_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_MAXIMAL_COMPLEMENT) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF (m:A->bool)`;
                 `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`; `u:B->C`]
                MODULE_LOCALIZATION_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF (m:A->bool)`;
                 `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`; `v:C->D`]
                MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:A->bool` o check (is_forall o concl) o
    check (free_in `module_exactness:(A#A->bool)ring->
       ((B#A->bool)group#((A#A->bool)->(B#A->bool)->(B#A->bool)))#
       ((C#A->bool)group#((A#A->bool)->(C#A->bool)->(C#A->bool)))#
       ((D#A->bool)group#((A#A->bool)->(D#A->bool)->(D#A->bool)))->
       ((B#A->bool)->(C#A->bool))#((C#A->bool)->(D#A->bool))->bool` o
           concl)) THEN
  ASM_REWRITE_TAC[module_exactness; group_image; group_kernel] THEN
  DISCH_THEN(MP_TAC o SPEC
   `module_fractionate r (ring_carrier r DIFF m) (M2:C group#(A->C->C)) y` o
    REWRITE_RULE[SUBSET] o
    MATCH_MP (SET_RULE `!s t:Z->bool. s = t ==> t SUBSET s`)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; MODULE_FRACTIONATE_IN_CARRIER] THEN
    ASM_SIMP_TAC[module_fractionate; RING_MULTSYS] THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B#A->bool` (CONJUNCTS_THEN2 MP_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `t:A`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[module_fractionate; RING_MULTSYS] THEN
  ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV; RING_MULTSYS] THEN
  REWRITE_TAC[module_localequiv] THEN ASM_SIMP_TAC[RING_MULTSYS] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  REWRITE_TAC[prime_ideal] THEN
  DISCH_THEN(MP_TAC o SPECL [`w':A`; `t:A`] o CONJUNCT2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_DIFF]) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
    check (fun th ->
      is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "SUBSET")) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; RING_MUL; group_image] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `SND (M1:B group#(A->B->B)) (ring_mul r w' (ring_1 r)) x` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN o
    check (fun th ->
      concl th = `module (r:A ring) (M1:B group#(A->B->B))`)) THEN
  ASM_SIMP_TAC[RING_MUL; RING_1]);;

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
   [DISCH_THEN SUBST_ALL_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
    ASM_SIMP_TAC[MODULE_FRACTIONATE_EQ_0; GROUP_ID] THEN
    EXISTS_TAC `ring_1 r:A` THEN REWRITE_TAC[IN_DIFF; RING_1] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [prime_ideal]) THEN
      SIMP_TAC[PROPER_IDEAL];
      MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                     `SND(M:B group#(A->B->B))`] MODULE_SMUL_ID) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[RING_1]];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `x:B`]
                  MODULE_EQ_0_LOCALIZATIONS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL]]);;

let MODULE_TRIVIAL_LOCALIZATIONS_PRIME = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (trivial_group(FST M) <=>
             !p. prime_ideal r p
                 ==> trivial_group(FST(module_localization r
                                        (ring_carrier r DIFF p) M)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[trivial_group] THEN DISCH_TAC THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
    MATCH_MP_TAC(SET_RULE
     `!s c:Z. c IN s /\ (!x. x IN s ==> x = c) ==> s = {c}`) THEN
    REWRITE_TAC[GROUP_ID] THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`w:B#A->bool`; `x:B`; `a:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MODULE_LOCALEQUIV_EQ_0] THEN
    EXISTS_TAC `ring_1 r:A` THEN
    REWRITE_TAC[IN_DIFF; RING_1] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [prime_ideal]) THEN
      SIMP_TAC[PROPER_IDEAL];
      SUBGOAL_THEN `x = group_id(FST(M:B group#(A->B->B)))` SUBST1_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                     `SND(M:B group#(A->B->B))`] MODULE_SMUL_ID) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[RING_1]];
    DISCH_TAC THEN ASM_SIMP_TAC[MODULE_TRIVIAL_LOCALIZATIONS] THEN
    ASM_MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL]]);;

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
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP MODULE_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `N':C group#(A->C->C)`; `M:B group#(A->B->B)`;
      `N:D group#(A->D->D)`; `M:B group#(A->B->B)`; `u:C->D`; `\x:B. x`]
     TENSOR_MODULE_MAP_GEN) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
    ABBREV_TAC
     `um = tensor_module_map r (N':C group#(A->C->C),M:B group#(A->B->B))
                               (N:D group#(A->D->D),M) (u:C->D) (\x. x)` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:A->bool`;
      `tensor_module r (N':C group#(A->C->C),M:B group#(A->B->B))`;
      `tensor_module r (N:D group#(A->D->D),M:B group#(A->B->B))`;
      `um:((C#B->A)->bool)->((D#B->A)->bool)`] MODULE_LOCALIZATION_MAP) THEN
    ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:A->bool`; `N':C group#(A->C->C)`; `N:D group#(A->D->D)`;
      `u:C->D`] MODULE_MONOMORPHISM_MODULE_LOCALIZATION_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
      MODULE_MODULE_LOCALIZATION) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N':C group#(A->C->C)`]
      MODULE_MODULE_LOCALIZATION) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:D group#(A->D->D)`]
      MODULE_MODULE_LOCALIZATION) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL
     [`ring_localization r (s:A->bool)`;
      `module_localization r s (M:B group#(A->B->B))`;
      `module_localization r s (N':C group#(A->C->C))`;
      `module_localization r s (N:D group#(A->D->D))`;
      `module_localization_map r s
        (N':C group#(A->C->C),N:D group#(A->D->D)) (u:C->D)`]
     FLAT_MODULE_TENSOR_MONOMORPHISM) THEN
    MP_TAC(ISPECL
     [`ring_localization r (s:A->bool)`;
      `module_localization r s (N':C group#(A->C->C))`;
      `module_localization r s (M:B group#(A->B->B))`;
      `module_localization r s (N:D group#(A->D->D))`;
      `module_localization r s (M:B group#(A->B->B))`;
      `module_localization_map r s
        (N':C group#(A->C->C),N:D group#(A->D->D)) (u:C->D)`;
      `\x:B#A->bool. x`] TENSOR_MODULE_MAP_GEN) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID;
                 MODULE_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    STRIP_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:D group#(A->D->D)`;
                   `M:B group#(A->B->B)`]
      MODULE_ISOMORPHISM_LOCALIZATION_TENSOR) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N':C group#(A->C->C)`;
                   `M:B group#(A->B->B)`]
      MODULE_ISOMORPHISM_LOCALIZATION_TENSOR) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `k1:(((C#B->A)->bool)#A->bool)->
                  ((C#A->bool)#(B#A->bool)->A#A->bool)->bool` THEN
    STRIP_TAC THEN
    X_GEN_TAC `k2:(((D#B->A)->bool)#A->bool)->
                  ((D#A->bool)#(B#A->bool)->A#A->bool)->bool` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!w. w IN group_carrier(FST(module_localization r s
                (tensor_module r (N':C group#(A->C->C),M:B group#(A->B->B)))))
          ==> (k2:(((D#B->A)->bool)#A->bool)->
                  ((D#A->bool)#(B#A->bool)->A#A->bool)->bool)
              (module_localization_map r s
                (tensor_module r (N',M),
                 tensor_module r (N:D group#(A->D->D),M))
                (um:((C#B->A)->bool)->((D#B->A)->bool)) w) =
              tensor_module_map (ring_localization r s)
               (module_localization r s N',module_localization r s M)
               (module_localization r s N,module_localization r s M)
               (module_localization_map r s (N',N) (u:C->D)) (\x. x)
               ((k1:(((C#B->A)->bool)#A->bool)->
                    ((C#A->bool)#(B#A->bool)->A#A->bool)->bool) w)`
    (LABEL_TAC "square") THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `s:A->bool`;
        `tensor_module r (N':C group#(A->C->C),M:B group#(A->B->B))`;
        `tensor_module (ring_localization r s)
          (module_localization r s (N:D group#(A->D->D)),
           module_localization r s (M:B group#(A->B->B)))`;
        `(k2:(((D#B->A)->bool)#A->bool)->
             ((D#A->bool)#(B#A->bool)->A#A->bool)->bool) o
         module_localization_map r s
          (tensor_module r (N':C group#(A->C->C),M:B group#(A->B->B)),
           tensor_module r (N:D group#(A->D->D),M))
          (um:((C#B->A)->bool)->((D#B->A)->bool))`;
        `tensor_module_map (ring_localization r s)
          (module_localization r s (N':C group#(A->C->C)),
           module_localization r s (M:B group#(A->B->B)))
          (module_localization r s (N:D group#(A->D->D)),
           module_localization r s M)
          (module_localization_map r s (N',N) (u:C->D)) (\x. x) o
         (k1:(((C#B->A)->bool)#A->bool)->
             ((C#A->bool)#(B#A->bool)->A#A->bool)->bool)`]
       MODULE_HOMOMORPHISMS_EQ_FROM_MODULE_LOCALIZATION) THEN
      ASM_REWRITE_TAC[o_THM; MODULE_TENSOR_MODULE] THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC
         `module_localization r s
           (tensor_module r (N:D group#(A->D->D),M:B group#(A->B->B)))` THEN
        ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC
         `tensor_module (ring_localization r s)
           (module_localization r s (N':C group#(A->C->C)),
            module_localization r s (M:B group#(A->B->B)))` THEN
        ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MODULE_LOCALIZATION_MAP_FRACTIONATE;
                   MODULE_TENSOR_MODULE] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `N':C group#(A->C->C)`; `M:B group#(A->B->B)`;
        `restrict_scalars (ring_fractionate r (s:A->bool))
          (tensor_module (ring_localization r s)
            (module_localization r s (N:D group#(A->D->D)),
             module_localization r s (M:B group#(A->B->B))))`;
        `(k2:(((D#B->A)->bool)#A->bool)->
             ((D#A->bool)#(B#A->bool)->A#A->bool)->bool) o
         module_fractionate r s
          (tensor_module r (N:D group#(A->D->D),M:B group#(A->B->B))) o
         (um:((C#B->A)->bool)->((D#B->A)->bool))`;
        `tensor_module_map (ring_localization r s)
          (module_localization r s (N':C group#(A->C->C)),
           module_localization r s (M:B group#(A->B->B)))
          (module_localization r s (N:D group#(A->D->D)),
           module_localization r s M)
          (module_localization_map r s (N',N) (u:C->D)) (\x. x) o
         (k1:(((C#B->A)->bool)#A->bool)->
             ((C#A->bool)#(B#A->bool)->A#A->bool)->bool) o
         module_fractionate r s
          (tensor_module r (N':C group#(A->C->C),M:B group#(A->B->B)))`]
       MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN) THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC
         `restrict_scalars (ring_fractionate r (s:A->bool))
           (module_localization r s
             (tensor_module r (N:D group#(A->D->D),M:B group#(A->B->B))))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC
           `tensor_module r (N:D group#(A->D->D),M:B group#(A->B->B))` THEN
          ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FRACTIONATE; MODULE_TENSOR_MODULE];
          MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN THEN
          EXISTS_TAC `ring_localization r (s:A->bool)` THEN
          ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]];
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC
         `restrict_scalars (ring_fractionate r (s:A->bool))
           (tensor_module (ring_localization r s)
             (module_localization r s (N':C group#(A->C->C)),
              module_localization r s (M:B group#(A->B->B))))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC
           `restrict_scalars (ring_fractionate r (s:A->bool))
             (module_localization r s
               (tensor_module r
                 (N':C group#(A->C->C),M:B group#(A->B->B))))` THEN
          CONJ_TAC THENL
           [ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FRACTIONATE;
                         MODULE_TENSOR_MODULE];
            MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN THEN
            EXISTS_TAC `ring_localization r (s:A->bool)` THEN
            ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]];
          MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN THEN
          EXISTS_TAC `ring_localization r (s:A->bool)` THEN
          ASM_REWRITE_TAC[]];
        MAP_EVERY X_GEN_TAC [`x:C`; `y:B`] THEN STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o SPEC `x:C` o
          MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
          check (fun th -> rand(concl th) = `u:C->D`)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER;
                     MODULE_LOCALIZATION_MAP_FRACTIONATE]];
      ALL_TAC] THEN
    REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC
     [`w:((C#B->A)->bool)#A->bool`; `w':((C#B->A)->bool)#A->bool`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_MONOMORPHISM o
      check (fun th -> rand(concl th) =
       `k1:(((C#B->A)->bool)#A->bool)->
           ((C#A->bool)#(B#A->bool)->A#A->bool)->bool`)) THEN
    REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) MATCH_MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_INJECTIVE] o
      check (fun th ->
        can (find_term (fun tm -> is_const tm &&
               fst(dest_const tm) = "tensor_module_map")) (concl th) &&
        can (find_term (fun tm -> is_const tm &&
               fst(dest_const tm) = "module_monomorphism")) (concl th))) THEN
    ASM_SIMP_TAC[] THEN
    REMOVE_THEN "square" (fun th -> ASM_SIMP_TAC[GSYM th])) in
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FLAT_MODULE_MODULE_LOCALIZATION THEN
    ASM_SIMP_TAC[RING_MULTSYS_MAXIMAL_COMPLEMENT];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[FLAT_MODULE_INCLUSION] THEN
  X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_RING_IDEAL) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r
      (module_on (ring_module r) (j:A->bool),M:B group#(A->B->B))`;
    `tensor_module r (ring_module r,M:B group#(A->B->B))`;
    `tensor_module_map r
      (module_on (ring_module r) (j:A->bool),M:B group#(A->B->B))
      (ring_module r,M) (\x. x) (\x. x)`]
   MODULE_MONOMORPHISM_LOCALIZATIONS) THEN
  REWRITE_TAC[MODULE_TENSOR_MODULE] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `module_on (ring_module r) (j:A->bool)`;
      `M:B group#(A->B->B)`; `ring_module (r:A ring)`;
      `M:B group#(A->B->B)`; `\x:A. x`; `\x:B. x`]
     TENSOR_MODULE_MAP_GEN) THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; MODULE_HOMOMORPHISM_ID;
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
