(* ========================================================================= *)
(* Endomorphisms of finitely generated modules over a commutative ring:      *)
(* Cayley-Hamilton, trace, determinant and characteristic polynomial, and    *)
(* canonical forms over a field.                                             *)
(*                                                                           *)
(*   module_bicommutant r M h         the commutative ring of endomorphisms  *)
(*                                    commuting with all that commute with h *)
(*   module_trace r M f, module_det r M f, module_charpoly r M f             *)
(*                                    of an endomorphism f of a free module  *)
(*                                    of finite rank, in any finite basis;   *)
(*                                    ring_0 r, ring_1 r, poly_1 r otherwise *)
(*   endomorphism_poly_module r M h   M as a module over r[X], X acting as h *)
(*   module_minimal_polynomial r M h  the monic generator of its annihilator *)
(*                                    (poly_0 r if there is none)            *)
(*   jordan_module f c k              the cyclic module f[X]/((X - c)^k)     *)
(*   jordan_vector, companion_vector  the classes of (X - c)^i and of X^t in *)
(*                                    f[X]/((X - c)^k) and in f[X]/(d)       *)
(*   block_basis_vector, jordan_basis_vector                                 *)
(*                                    bases of the summands of a finite sum  *)
(*                                    of modules, listed block by block      *)
(*   ring_matrix_block_index k i      the block in which the position i lies *)
(*   ring_matrix_block_diagonal, ring_matrix_jordan, ring_matrix_companion   *)
(*                                    the block diagonal matrices            *)
(*   module_bicommutant_family r M hs the bicommutant of a commuting family  *)
(*                                                                           *)
(* A matrix a of an endomorphism f on a set b of generators is indexed by b  *)
(* itself and has the images of the generators as its columns:               *)
(*   f y = sum_z a(z,y) z for y in b.                                        *)
(*                                                                           *)
(* Main results: Cayley-Hamilton for an endomorphism of a module with n      *)
(* generators (a monic relation of degree n), by the determinant trick in    *)
(* its module over r[X] (MODULE_CAYLEY_HAMILTON, and                         *)
(* MODULE_CAYLEY_HAMILTON_IDEAL for the form with an ideal, as in            *)
(* Atiyah-Macdonald, Introduction to Commutative Algebra), and again for     *)
(* module_charpoly; the laws of trace and determinant; the perfect pairing   *)
(* of a finite free algebra with a functional whose Gram determinant is a    *)
(* unit; and for a finitely generated module over a field, from the          *)
(* structure theory of Algebra/pidmodules.ml, the rational canonical form    *)
(* (RATIONAL_CANONICAL_FORM) and the Jordan form (JORDAN_FORM), each with    *)
(* its uniqueness, the criterion for a basis of eigenvectors                 *)
(* (ENDOMORPHISM_DIAGONALIZABLE), and the matrix forms up to similarity.     *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/vectorspaces.ml";;
needs "Algebra/field_modules.ml";;
needs "Algebra/tensor.ml";;
needs "Algebra/pidmodules.ml";;
needs "Algebra/matrix_groups.ml";;
needs "Algebra/matrix_modules.ml";;

(* ========================================================================= *)
(* Cayley-Hamilton for finitely generated modules. The bicommutant of the    *)
(* endomorphism, a commutative ring of endomorphisms that contains it and    *)
(* the scalars, makes the module a module over r[X], and the determinant     *)
(* trick is done there, with ring_det of Library/ring_det.ml.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The bicommutant of a set hs of pairwise commuting endomorphisms of a      *)
(* module M: the r-linear endomorphisms of M (restricted to the carrier)     *)
(* commuting with every r-linear endomorphism that commutes with all of hs.  *)
(* It is a commutative ring under pointwise addition and composition         *)
(* (MODULE_BICOMMUTANT_FAMILY) containing the scalars and the members of hs  *)
(* (MODULE_BICOMMUTANT_FAMILY_SCALAR), and M is a module over it by          *)
(* evaluation (MODULE_BICOMMUTANT_FAMILY_MODULE).                            *)
(* ------------------------------------------------------------------------- *)

let module_bicommutant_family = new_definition
 `module_bicommutant_family r (M:B group#(A->B->B)) (hs:(B->B)->bool) =
        ring({f | f IN EXTENSIONAL (group_carrier(FST M)) /\
                  module_homomorphism r (M,M) f /\
                  !g. module_homomorphism r (M,M) g /\
                      (!h x. h IN hs /\ x IN group_carrier(FST M)
                             ==> g(h x) = h(g x))
                      ==> !x. x IN group_carrier(FST M) ==> f(g x) = g(f x)},
             RESTRICTION (group_carrier(FST M)) (\x. group_id(FST M)),
             RESTRICTION (group_carrier(FST M)) (\x. x),
             (\f. RESTRICTION (group_carrier(FST M))
                    (\x. group_inv (FST M) (f x))),
             (\f g. RESTRICTION (group_carrier(FST M))
                      (\x. group_mul (FST M) (f x) (g x))),
             (\f g. RESTRICTION (group_carrier(FST M)) (\x. f(g x))))`;;

let MODULE_BICOMMUTANT_FAMILY_PAIR = prove
 (`!r G (e:A->B->B) hs.
        module_bicommutant_family r (G,e) hs =
        ring({f | f IN EXTENSIONAL (group_carrier G) /\
                  module_homomorphism r ((G,e),(G,e)) f /\
                  !g. module_homomorphism r ((G,e),(G,e)) g /\
                      (!h x. h IN hs /\ x IN group_carrier G
                             ==> g(h x) = h(g x))
                      ==> !x. x IN group_carrier G ==> f(g x) = g(f x)},
             RESTRICTION (group_carrier G) (\x. group_id G),
             RESTRICTION (group_carrier G) (\x. x),
             (\f. RESTRICTION (group_carrier G) (\x. group_inv G (f x))),
             (\f g. RESTRICTION (group_carrier G)
                      (\x. group_mul G (f x) (g x))),
             (\f g. RESTRICTION (group_carrier G) (\x. f(g x))))`,
  REWRITE_TAC[module_bicommutant_family]);;

let MODULE_BICOMMUTANT_FAMILY = prove
 (`!r G (e:A->B->B) hs.
        module r (G,e) /\
        (!h. h IN hs ==> module_homomorphism r ((G,e),(G,e)) h) /\
        (!h h' x. h IN hs /\ h' IN hs /\ x IN group_carrier G
                  ==> h(h' x) = h'(h x))
        ==> ring_carrier(module_bicommutant_family r (G,e) hs) =
              {f | f IN EXTENSIONAL (group_carrier G) /\
                   module_homomorphism r ((G,e),(G,e)) f /\
                   !g. module_homomorphism r ((G,e),(G,e)) g /\
                       (!h x. h IN hs /\ x IN group_carrier G
                              ==> g(h x) = h(g x))
                       ==> !x. x IN group_carrier G ==> f(g x) = g(f x)} /\
            ring_0(module_bicommutant_family r (G,e) hs) =
              RESTRICTION (group_carrier G) (\x. group_id G) /\
            ring_1(module_bicommutant_family r (G,e) hs) =
              RESTRICTION (group_carrier G) (\x. x) /\
            ring_neg(module_bicommutant_family r (G,e) hs) =
              (\f. RESTRICTION (group_carrier G) (\x. group_inv G (f x))) /\
            ring_add(module_bicommutant_family r (G,e) hs) =
              (\f g. RESTRICTION (group_carrier G)
                       (\x. group_mul G (f x) (g x))) /\
            ring_mul(module_bicommutant_family r (G,e) hs) =
              (\f g. RESTRICTION (group_carrier G) (\x. f(g x)))`,
  (* Tactics for the closure conditions and for the ring axioms *)
  let op_tac f g =
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; f; g]
      MODULE_ENDOMORPHISM_OPERATIONS) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID]
  and comm_tac =
    X_GEN_TAC `k:B->B` THEN DISCH_THEN(fun kth ->
      REPEAT(FIRST_X_ASSUM(ASSUME_TAC o C MATCH_MP kth)) THEN
      ASSUME_TAC(CONJUNCT1 kth)) THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS)) THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_INV; GROUP_MUL]
  and fin_tac vs =
    REMOVE_THEN "hh" (K ALL_TAC) THEN REMOVE_THEN "hc" (K ALL_TAC) THEN
    MAP_EVERY (fun v ->
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; v]
        MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC)) vs THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM]) THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `t:B` THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_ID; GROUP_MUL_LID;
                 GROUP_MUL_LINV; GROUP_MUL_ASSOC] in
  let ax_tac vs = MAP_EVERY X_GEN_TAC vs THEN STRIP_TAC THEN fin_tac vs in
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hh") (LABEL_TAC "hc"))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall
           (concl MODULE_BICOMMUTANT_FAMILY_PAIR)))))
   (CONJUNCT2 ring_tybij)))) THEN
  REWRITE_TAC[GSYM MODULE_BICOMMUTANT_FAMILY_PAIR] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    ASM_REWRITE_TAC[ring_carrier; ring_0; ring_1; ring_neg; ring_add;
                    ring_mul]] THEN
  REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT CONJ_TAC THENL
   [op_tac `\x:B. x` `\x:B. x`;
    comm_tac;
    op_tac `\x:B. x` `\x:B. x`;
    comm_tac;
    X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN CONJ_TAC THENL
     [op_tac `f:B->B` `f:B->B`; comm_tac];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `g:B->B`] THEN STRIP_TAC THEN
    CONJ_TAC THENL [op_tac `f:B->B` `g:B->B`; comm_tac];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `g:B->B`] THEN STRIP_TAC THEN
    CONJ_TAC THENL [op_tac `f:B->B` `g:B->B`; comm_tac];
    RULE_ASSUM_TAC(REWRITE_RULE[abelian_group]) THEN
    ax_tac [`f:B->B`; `g:B->B`];
    ax_tac [`f:B->B`; `g:B->B`; `k:B->B`];
    ax_tac [`f:B->B`];
    ax_tac [`f:B->B`];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `g:B->B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "pf")))
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "pg")))) THEN
    SUBGOAL_THEN
     `!h t. h IN hs /\ t IN group_carrier G ==> (g:B->B)(h t) = h(g t)`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`h:B->B`; `t:B`] THEN STRIP_TAC THEN
      USE_THEN "pg" (MP_TAC o SPEC `h:B->B`) THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[];
        DISCH_THEN(MP_TAC o SPEC `t:B`) THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!t. t IN group_carrier G ==> (f:B->B)(g t) = g(f t)`
    ASSUME_TAC THENL
     [USE_THEN "pf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    fin_tac [`f:B->B`; `g:B->B`];
    ax_tac [`f:B->B`; `g:B->B`; `k:B->B`];
    ax_tac [`f:B->B`];
    ax_tac [`f:B->B`; `g:B->B`; `k:B->B`]]);;

let MODULE_BICOMMUTANT_FAMILY_SCALAR = prove
 (`!r G (e:A->B->B) hs.
        module r (G,e) /\
        (!h. h IN hs ==> module_homomorphism r ((G,e),(G,e)) h) /\
        (!h h' x. h IN hs /\ h' IN hs /\ x IN group_carrier G
                  ==> h(h' x) = h'(h x))
        ==> ring_homomorphism (r,module_bicommutant_family r (G,e) hs)
              (\a. RESTRICTION (group_carrier G) (e a)) /\
            !h. h IN hs
                ==> RESTRICTION (group_carrier G) h IN
                    ring_carrier(module_bicommutant_family r (G,e) hs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP MODULE_BICOMMUTANT_FAMILY th]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL;
              RESTRICTION_EXTENSION] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_ALT; RESTRICTION] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_ALT]) THEN
  MODULE_ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL;
                      GROUP_MUL] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
  ASM_REWRITE_TAC[]);;

let MODULE_BICOMMUTANT_FAMILY_MODULE = prove
 (`!r G (e:A->B->B) hs.
        module r (G,e) /\
        (!h. h IN hs ==> module_homomorphism r ((G,e),(G,e)) h) /\
        (!h h' x. h IN hs /\ h' IN hs /\ x IN group_carrier G
                  ==> h(h' x) = h'(h x))
        ==> module (module_bicommutant_family r (G,e) hs) (G,I)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_BICOMMUTANT_FAMILY) THEN
  ABBREV_TAC `C = module_bicommutant_family r (G,(e:A->B->B)) hs` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC(GEN `c:B->B` (DISCH `(c:B->B) IN ring_carrier C`
      (CONJUNCT1(CONJUNCT2(REWRITE_RULE[th; IN_ELIM_THM]
        (ASSUME `(c:B->B) IN ring_carrier C`)))))))
   STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[module_def; I_THM; RESTRICTION] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[MODULE_ENDOMORPHISM_GROUP_FACTS]);;

(* ------------------------------------------------------------------------- *)
(* Sums and powers in the bicommutant of a family are computed pointwise: a  *)
(* finite sum of its elements is their sum in M at every x                   *)
(* (MODULE_BICOMMUTANT_FAMILY_SUM), the n-th power of f is ITER n f on the   *)
(* carrier (MODULE_BICOMMUTANT_FAMILY_RING_POW), and for a member h of the   *)
(* family the n-th power of its restriction to the carrier is ITER n h,      *)
(* which maps the carrier into itself (MODULE_BICOMMUTANT_FAMILY_POW). Two   *)
(* elements that agree on the carrier are equal                              *)
(* (MODULE_BICOMMUTANT_FAMILY_EXTENSIONAL_EQ).                               *)
(* ------------------------------------------------------------------------- *)

let MODULE_BICOMMUTANT_FAMILY_SUM = prove
 (`!r G (e:A->B->B) hs (f:K->B->B) x k.
        module r (G,e) /\
        (!h. h IN hs ==> module_homomorphism r ((G,e),(G,e)) h) /\
        (!h h' x. h IN hs /\ h' IN hs /\ x IN group_carrier G
                  ==> h(h' x) = h'(h x)) /\
        x IN group_carrier G /\ FINITE k /\
        (!i. i IN k
             ==> f i IN ring_carrier(module_bicommutant_family r (G,e) hs))
        ==> ring_sum (module_bicommutant_family r (G,e) hs) k f x =
            group_sum G k (\i. f i x)`,
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `hs:(B->B)->bool`; `f:K->B->B`;
    `x:B`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `hs:(B->B)->bool`]
    MODULE_BICOMMUTANT_FAMILY) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_CLAUSES; RESTRICTION; GROUP_SUM_CLAUSES_EXISTS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `k:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:K->B->B) i x IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:K->B->B) i IN
      ring_carrier(module_bicommutant_family r (G,(e:A->B->B)) hs)` THEN
    USE_THEN "car" SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; MODULE_HOMOMORPHISM_ALT] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; RESTRICTION; ABELIAN_GROUP_SUM_CLAUSES;
               FINITE_RESTRICT]);;

let MODULE_BICOMMUTANT_FAMILY_RING_POW = prove
 (`!r G (e:A->B->B) hs f m x.
        module r (G,e) /\
        (!h. h IN hs ==> module_homomorphism r ((G,e),(G,e)) h) /\
        (!h h' x. h IN hs /\ h' IN hs /\ x IN group_carrier G
                  ==> h(h' x) = h'(h x)) /\
        x IN group_carrier G
        ==> ring_pow (module_bicommutant_family r (G,e) hs) f m x =
            ITER m f x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> (a /\ b /\ c) ==> d ==> e`] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP MODULE_BICOMMUTANT_FAMILY) THEN
  SPEC_TAC(`x:B`,`x:B`) THEN SPEC_TAC(`m:num`,`m:num`) THEN
  INDUCT_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_pow; ITER; RESTRICTION]);;

let MODULE_BICOMMUTANT_FAMILY_POW = prove
 (`!r G (e:A->B->B) hs h n x.
        module r (G,e) /\
        (!h. h IN hs ==> module_homomorphism r ((G,e),(G,e)) h) /\
        (!h h' x. h IN hs /\ h' IN hs /\ x IN group_carrier G
                  ==> h(h' x) = h'(h x)) /\
        h IN hs /\ x IN group_carrier G
        ==> ring_pow (module_bicommutant_family r (G,e) hs)
                     (RESTRICTION (group_carrier G) h) n x = ITER n h x /\
            ITER n h x IN group_carrier G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `hs:(B->B)->bool`]
    MODULE_BICOMMUTANT_FAMILY) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ring_pow; ITER; RESTRICTION] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_ALT]) THEN
  ASM_SIMP_TAC[]);;

let MODULE_BICOMMUTANT_FAMILY_EXTENSIONAL_EQ = prove
 (`!r G (e:A->B->B) hs f q.
        module r (G,e) /\
        (!h. h IN hs ==> module_homomorphism r ((G,e),(G,e)) h) /\
        (!h h' x. h IN hs /\ h' IN hs /\ x IN group_carrier G
                  ==> h(h' x) = h'(h x)) /\
        f IN ring_carrier(module_bicommutant_family r (G,e) hs) /\
        q IN ring_carrier(module_bicommutant_family r (G,e) hs) /\
        (!x. x IN group_carrier G ==> f x = q x)
        ==> f = q`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> (a /\ b /\ c) ==> d ==> e`] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[CONJUNCT1(MATCH_MP MODULE_BICOMMUTANT_FAMILY th)]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier(G:B group)` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The bicommutant of one endomorphism h is the bicommutant of the set {h}:  *)
(* a commutative ring of endomorphisms containing h and the scalars, so it   *)
(* contains r[h] and determinants over it make sense. Sums and powers in it  *)
(* are computed pointwise, and the module is a module over it by evaluation. *)
(* ------------------------------------------------------------------------- *)

let module_bicommutant = new_definition
 `module_bicommutant r (M:B group#(A->B->B)) (h:B->B) =
        module_bicommutant_family r M {h}`;;

let MODULE_BICOMMUTANT_PAIR = prove
 (`!r G (e:A->B->B) h.
        module_bicommutant r (G,e) h =
        ring({f | f IN EXTENSIONAL (group_carrier G) /\
                  module_homomorphism r ((G,e),(G,e)) f /\
                  !g. module_homomorphism r ((G,e),(G,e)) g /\
                      (!x. x IN group_carrier G ==> g(h x) = h(g x))
                      ==> !x. x IN group_carrier G ==> f(g x) = g(f x)},
             RESTRICTION (group_carrier G) (\x. group_id G),
             RESTRICTION (group_carrier G) (\x. x),
             (\f. RESTRICTION (group_carrier G) (\x. group_inv G (f x))),
             (\f g. RESTRICTION (group_carrier G)
                      (\x. group_mul G (f x) (g x))),
             (\f g. RESTRICTION (group_carrier G) (\x. f(g x))))`,
  REWRITE_TAC[module_bicommutant; MODULE_BICOMMUTANT_FAMILY_PAIR] THEN
  REWRITE_TAC[IN_SING; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2]);;

let MODULE_BICOMMUTANT = prove
 (`!r G (e:A->B->B) h.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) h
        ==> ring_carrier(module_bicommutant r (G,e) h) =
              {f | f IN EXTENSIONAL (group_carrier G) /\
                   module_homomorphism r ((G,e),(G,e)) f /\
                   !g. module_homomorphism r ((G,e),(G,e)) g /\
                       (!x. x IN group_carrier G ==> g(h x) = h(g x))
                       ==> !x. x IN group_carrier G ==> f(g x) = g(f x)} /\
            ring_0(module_bicommutant r (G,e) h) =
              RESTRICTION (group_carrier G) (\x. group_id G) /\
            ring_1(module_bicommutant r (G,e) h) =
              RESTRICTION (group_carrier G) (\x. x) /\
            ring_neg(module_bicommutant r (G,e) h) =
              (\f. RESTRICTION (group_carrier G) (\x. group_inv G (f x))) /\
            ring_add(module_bicommutant r (G,e) h) =
              (\f g. RESTRICTION (group_carrier G)
                       (\x. group_mul G (f x) (g x))) /\
            ring_mul(module_bicommutant r (G,e) h) =
              (\f g. RESTRICTION (group_carrier G) (\x. f(g x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `{h:B->B}`]
    MODULE_BICOMMUTANT_FAMILY) THEN
  REWRITE_TAC[GSYM module_bicommutant] THEN
  REWRITE_TAC[IN_SING; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  ASM_REWRITE_TAC[]);;

let MODULE_BICOMMUTANT_SCALAR = prove
 (`!r G (e:A->B->B) h.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) h
        ==> ring_homomorphism (r,module_bicommutant r (G,e) h)
              (\a. RESTRICTION (group_carrier G) (e a)) /\
            RESTRICTION (group_carrier G) h IN
            ring_carrier(module_bicommutant r (G,e) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `{h:B->B}`]
    MODULE_BICOMMUTANT_FAMILY_SCALAR) THEN
  REWRITE_TAC[GSYM module_bicommutant] THEN
  REWRITE_TAC[IN_SING; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  ASM_REWRITE_TAC[]);;

let MODULE_BICOMMUTANT_SUM = prove
 (`!r G (e:A->B->B) h (f:K->B->B) x k.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) h /\
        x IN group_carrier G /\ FINITE k /\
        (!i. i IN k ==> f i IN ring_carrier(module_bicommutant r (G,e) h))
        ==> ring_sum (module_bicommutant r (G,e) h) k f x =
            group_sum G k (\i. f i x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `{h:B->B}`;
                 `f:K->B->B`; `x:B`; `k:K->bool`]
    MODULE_BICOMMUTANT_FAMILY_SUM) THEN
  REWRITE_TAC[GSYM module_bicommutant] THEN
  REWRITE_TAC[IN_SING; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  ASM_REWRITE_TAC[]);;

let MODULE_BICOMMUTANT_POW = prove
 (`!r G (e:A->B->B) h n x.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) h /\
        x IN group_carrier G
        ==> ring_pow (module_bicommutant r (G,e) h)
                     (RESTRICTION (group_carrier G) h) n x = ITER n h x /\
            ITER n h x IN group_carrier G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `{h:B->B}`;
                 `h:B->B`; `n:num`; `x:B`]
    MODULE_BICOMMUTANT_FAMILY_POW) THEN
  REWRITE_TAC[GSYM module_bicommutant] THEN
  REWRITE_TAC[IN_SING; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  ASM_REWRITE_TAC[]);;

let MODULE_BICOMMUTANT_MODULE = prove
 (`!r G (e:A->B->B) h.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) h
        ==> module (module_bicommutant r (G,e) h) (G,I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `{h:B->B}`]
    MODULE_BICOMMUTANT_FAMILY_MODULE) THEN
  REWRITE_TAC[GSYM module_bicommutant] THEN
  REWRITE_TAC[IN_SING; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The module over r[X] defined by an r-linear endomorphism h of a module M, *)
(* endomorphism_poly_module r M h (below: the r[X]-module of h): a           *)
(* polynomial p acts as p(h), evaluated with poly_extend in the bicommutant  *)
(* of h, a commutative ring of endomorphisms of M that contains h and the    *)
(* scalars. What the action is, for a module M and an endomorphism h of it:  *)
(* p sends x to the sum over i <= n of (coeff i p) (h^i x), for any n from   *)
(* poly_deg r p on (ENDOMORPHISM_POLY_MODULE_ACTION). So the constants act   *)
(* as the scalars (ENDOMORPHISM_POLY_MODULE_CONST), X acts as h              *)
(* (ENDOMORPHISM_POLY_MODULE_VAR), and each p acts as an r-linear map        *)
(* (MODULE_HOMOMORPHISM_ENDOMORPHISM_POLY_MODULE_SCALAR).                    *)
(* ------------------------------------------------------------------------- *)

let endomorphism_poly_module = new_definition
 `endomorphism_poly_module (r:A ring) (M:B group#(A->B->B)) (h:B->B) =
        (FST M,
         poly_extend (r,module_bicommutant r M h)
                     (\a. RESTRICTION (group_carrier(FST M)) (SND M a))
                     (\v:1. RESTRICTION (group_carrier(FST M)) h))`;;

let ENDOMORPHISM_POLY_MODULE = prove
 (`!r G (e:A->B->B) h.
        endomorphism_poly_module r (G,e) h =
        (G,poly_extend (r,module_bicommutant r (G,e) h)
                       (\a. RESTRICTION (group_carrier G) (e a))
                       (\v:1. RESTRICTION (group_carrier G) h))`,
  REWRITE_TAC[endomorphism_poly_module]);;

let FST_ENDOMORPHISM_POLY_MODULE = prove
 (`!r (M:B group#(A->B->B)) h. FST(endomorphism_poly_module r M h) = FST M`,
  REWRITE_TAC[endomorphism_poly_module]);;

let MODULE_ENDOMORPHISM_POLY_MODULE = prove
 (`!r (M:B group#(A->B->B)) h.
        module r M /\ module_homomorphism r (M,M) h
        ==> module (poly_ring r (:1)) (endomorphism_poly_module r M h)`,
  REWRITE_TAC[FORALL_PAIR_THM; ENDOMORPHISM_POLY_MODULE] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (:1)`;
    `module_bicommutant (r:A ring) (G,(e:A->B->B)) (h:B->B)`;
    `poly_extend (r,module_bicommutant r (G,e) h)
                 (\a. RESTRICTION (group_carrier G) ((e:A->B->B) a))
                 (\v:1. RESTRICTION (group_carrier G) (h:B->B))`;
    `G:B group`; `I:(B->B)->B->B`] MODULE_RESTRICT_SCALARS) THEN
  REWRITE_TAC[I_THM; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_BICOMMUTANT_MODULE] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
  ASM_SIMP_TAC[MODULE_BICOMMUTANT_SCALAR]);;

let ENDOMORPHISM_POLY_MODULE_CONST = prove
 (`!r (M:B group#(A->B->B)) h a x.
        module r M /\ module_homomorphism r (M,M) h /\
        a IN ring_carrier r /\ x IN group_carrier(FST M)
        ==> SND(endomorphism_poly_module r M h) (poly_const r a) x =
            SND M a x`,
  REWRITE_TAC[FORALL_PAIR_THM; ENDOMORPHISM_POLY_MODULE] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`; `a:A`; `x:B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`]
    MODULE_BICOMMUTANT_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[POLY_EXTEND_CONST; RESTRICTION]);;

let ENDOMORPHISM_POLY_MODULE_VAR = prove
 (`!r (M:B group#(A->B->B)) h x.
        module r M /\ module_homomorphism r (M,M) h /\
        x IN group_carrier(FST M)
        ==> SND(endomorphism_poly_module r M h) (poly_var r one) x = h x`,
  REWRITE_TAC[FORALL_PAIR_THM; ENDOMORPHISM_POLY_MODULE] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`; `x:B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`]
    MODULE_BICOMMUTANT_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[POLY_EXTEND_VAR; RESTRICTION]);;

let ENDOMORPHISM_POLY_MODULE_ACTION = prove
 (`!r (M:B group#(A->B->B)) h p n x.
        module r M /\ module_homomorphism r (M,M) h /\
        p IN ring_carrier(poly_ring r (:1)) /\ poly_deg r p <= n /\
        x IN group_carrier(FST M)
        ==> SND(endomorphism_poly_module r M h) p x =
            group_sum (FST M) (0..n) (\i. SND M (coeff i p) (ITER i h x))`,
  REWRITE_TAC[FORALL_PAIR_THM; ENDOMORPHISM_POLY_MODULE] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`; `p:(1->num)->A`;
    `n:num`; `x:B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`]
    MODULE_BICOMMUTANT_SCALAR) THEN
  MP_TAC(INST_TYPE [`:num`,`:K`]
   (ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`]
      MODULE_BICOMMUTANT_SUM)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`]
    MODULE_BICOMMUTANT_POW) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `C = module_bicommutant r (G,(e:A->B->B)) (h:B->B)` THEN
  REPEAT DISCH_TAC THEN FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_polynomial r (p:(1->num)->A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_POLY_RING_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `C:(B->B)ring`;
                 `\c. RESTRICTION (group_carrier G) ((e:A->B->B) c)`;
                 `\v:1. RESTRICTION (group_carrier G) (h:B->B)`;
                 `p:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW] THEN
    MP_TAC(ISPECL [`r:A ring`; `C:(B->B)ring`;
                   `\c. RESTRICTION (group_carrier G) ((e:A->B->B) c)`;
                   `coeff i (p:(1->num)->A)`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[COEFF_IN_CARRIER_ALT];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum G (0..poly_deg r p)
     (\i. (e:A->B->B) (coeff i p) (ITER i h x))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`]
      MODULE_BICOMMUTANT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_NUMSEG] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `coeff i (p:(1->num)->A) = ring_0 r` SUBST1_TAC THENL
     [MATCH_MP_TAC COEFF_ABOVE_DEG THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `x:B`] o check (fun th ->
      can (find_term ((=) `ITER:num->(B->B)->B->B`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MODULE_ASM_SIMP_TAC[]]);;

let MODULE_HOMOMORPHISM_ENDOMORPHISM_POLY_MODULE_SCALAR = prove
 (`!r (M:B group#(A->B->B)) h p.
        module r M /\ module_homomorphism r (M,M) h /\
        p IN ring_carrier(poly_ring r (:1))
        ==> module_homomorphism r (M,M)
             (SND(endomorphism_poly_module r M h) p)`,
  REWRITE_TAC[FORALL_PAIR_THM; ENDOMORPHISM_POLY_MODULE; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`; `p:(1->num)->A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (:1)`; `module_bicommutant r (G,(e:A->B->B)) h`;
    `poly_extend (r,module_bicommutant r (G,e) h)
                 (\a. RESTRICTION (group_carrier G) ((e:A->B->B) a))
                 (\v:1. RESTRICTION (group_carrier G) (h:B->B))`;
    `p:(1->num)->A`] RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_SIMP_TAC[MODULE_BICOMMUTANT; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
  ASM_SIMP_TAC[MODULE_BICOMMUTANT_SCALAR]);;

(* ------------------------------------------------------------------------- *)
(* An endomorphism h has a matrix a with respect to any generating set b,    *)
(* with the images of the generators as its columns: h y = sum_z a(z,y) z    *)
(* for y in b. The determinant trick, in a module over any ring: if a matrix *)
(* m over the ring kills the vector of the elements of a finite set b (the   *)
(* sum over z of m(y,z) z is 0 for y in b), its determinant kills each of    *)
(* them (MODULE_RING_DET_ANNIHILATES: multiply by the adjugate). Applied in  *)
(* the r[X]-module of h to the transpose of (delta(y,z) X - a(y,z)), whose   *)
(* determinant is the characteristic polynomial of a: that polynomial kills  *)
(* the elements of b (ENDOMORPHISM_POLY_MODULE_RING_CHARPOLY_GENERATORS),    *)
(* and the whole module if b generates it                                    *)
(* (ENDOMORPHISM_POLY_MODULE_RING_CHARPOLY). In the bicommutant this says    *)
(* that the determinant of (delta(y,z) h - a(y,z)) kills every element of b  *)
(* (MODULE_BICOMMUTANT_CHARMATRIX_DET).                                      *)
(* ------------------------------------------------------------------------- *)

let MODULE_ENDOMORPHISM_MATRIX_EXISTS = prove
 (`!r G (e:A->B->B) h b.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) h /\
        b SUBSET group_carrier G /\
        module_span r (G,e) b = group_carrier G
        ==> ?a:B->B->A.
              (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
              (!y. y IN b ==> h y = group_sum G b (\z. e (a z y) z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?c:B->B->A. !y. y IN b
                    ==> (!z. c y z IN ring_carrier r) /\
                        h y = group_sum G b (\z. (e:A->B->B) (c y z) z)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `y:B` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
      MODULE_SPAN_FREE_MODULE_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(h:B->B) y` o REWRITE_RULE[EXTENSION]) THEN
    REWRITE_TAC[IN_IMAGE; CONJUNCT1 FREE_MODULE; IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_ALT]) THEN
      ASM_MESON_TAC[SUBSET];
      DISCH_THEN(X_CHOOSE_THEN `d:B->A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `\z. if z IN b then (d:B->A) z else ring_0 r` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
        SIMP_TAC[]]];
    DISCH_THEN(X_CHOOSE_TAC `c:B->B->A`) THEN
    EXISTS_TAC `\z y. (c:B->B->A) y z` THEN ASM_SIMP_TAC[]]);;

let MODULE_RING_DET_ANNIHILATES = prove
 (`!r G (e:A->B->B) b (m:B->B->A).
        module r (G,e) /\ FINITE b /\ b SUBSET group_carrier G /\
        (!y z. y IN b /\ z IN b ==> m y z IN ring_carrier r) /\
        (!y. y IN b ==> group_sum G b (\z. e (m y z) z) = group_id G)
        ==> !w. w IN b ==> e (ring_det r b m) w = group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!z:B. z IN b ==> z IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`;
                 `b:B->bool`; `\y. ring_cofactor r b (m:B->B->A) y w`;
                 `m:B->B->A`; `\z:B. z`] MODULE_GROUP_SUM_SMUL_EXPAND) THEN
  ASM_SIMP_TAC[RING_COFACTOR] THEN
  MATCH_MP_TAC(MESON[] `(a:B) = c /\ b = d ==> a = b ==> d = c`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ_ID THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN MODULE_ASM_SIMP_TAC[RING_COFACTOR];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum G b
     (\z:B. if z = w then (e:A->B->B) (ring_det r b (m:B->B->A)) w
            else group_id G)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_CASES_TAC `z:B = w` THENL
     [ALL_TAC; FIRST_X_ASSUM(ASSUME_TAC o GSYM)] THEN
    ASM_SIMP_TAC[RING_DET_ADJUGATE_COLUMNS] THEN MODULE_ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[GROUP_SUM_DELTA] THEN MODULE_ASM_SIMP_TAC[RING_DET]]);;

let ENDOMORPHISM_POLY_MODULE_RING_CHARPOLY_GENERATORS = prove
 (`!r G (e:A->B->B) h b (a:B->B->A).
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) h /\
        FINITE b /\ b SUBSET group_carrier G /\
        (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
        (!y. y IN b ==> h y = group_sum G b (\z. e (a z y) z))
        ==> !w. w IN b
                ==> SND(endomorphism_poly_module r (G,e) h)
                       (ring_charpoly r b a) w = group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `!z:B. z IN b ==> z IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`]
    MODULE_ENDOMORPHISM_POLY_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`]
    ENDOMORPHISM_POLY_MODULE_CONST) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`]
    ENDOMORPHISM_POLY_MODULE_VAR) THEN
  ASM_REWRITE_TAC[ENDOMORPHISM_POLY_MODULE; FST; SND] THEN
  ABBREV_TAC
   `act = poly_extend (r,module_bicommutant r (G,e) h)
           (\a. RESTRICTION (group_carrier G) ((e:A->B->B) a))
           (\v:1. RESTRICTION (group_carrier G) (h:B->B))` THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `a:B->B->A`]
    RING_CHARPOLY_TRANSP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ring_charpoly] THEN
  MATCH_MP_TAC MODULE_RING_DET_ANNIHILATES THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y:B`; `z:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `\i j. (a:B->B->A) j i`; `y:B`; `z:B`]
      RING_CHARPOLY_ENTRY) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`; `G:B group`;
                 `act:((1->num)->A)->B->B`] MODULE_SUB_SMUL) THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`; `G:B group`;
                 `act:((1->num)->A)->B->B`] MODULE_0_SMUL) THEN
  MP_TAC(ISPEC `poly_ring (r:A ring) (:1)` RING_0) THEN
  ASM_REWRITE_TAC[CONJUNCT2 POLY_RING_CLAUSES] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN b ==> (e:A->B->B) ((a:B->B->A) z y) z IN group_carrier G`
  ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum G b
     (\z. group_mul G (if z = y then (h:B->B) y else group_id G)
                      (group_inv G ((e:A->B->B) ((a:B->B->A) z y) z)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_CASES_TAC `z:B = y` THENL
     [ALL_TAC; FIRST_X_ASSUM(ASSUME_TAC o GSYM)] THEN
    ASM_SIMP_TAC[group_div; POLY_VAR_UNIV; POLY_CONST];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_MUL o
    lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; ABELIAN_GROUP_SUM_INV; GROUP_INV] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[GROUP_SUM; GROUP_ID];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_SUM_DELTA; GROUP_SUM; GROUP_MUL_RINV]);;

let MODULE_BICOMMUTANT_CHARMATRIX_DET = prove
 (`!r G (e:A->B->B) h b (a:B->B->A).
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) h /\
        FINITE b /\ b SUBSET group_carrier G /\
        (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
        (!y. y IN b ==> h y = group_sum G b (\z. e (a z y) z))
        ==> !w. w IN b
                ==> ring_det (module_bicommutant r (G,e) h) b
                     (\y z. ring_sub (module_bicommutant r (G,e) h)
                              (if y = z then RESTRICTION (group_carrier G) h
                               else ring_0 (module_bicommutant r (G,e) h))
                              (RESTRICTION (group_carrier G) (e (a y z)))) w =
                    group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `module_bicommutant r (G,(e:A->B->B)) h`;
                 `\c. RESTRICTION (group_carrier G) ((e:A->B->B) c)`;
                 `b:B->bool`; `a:B->B->A`;
                 `RESTRICTION (group_carrier G) (h:B->B)`]
    RING_CHARPOLY_EXTEND) THEN
  ASM_SIMP_TAC[MODULE_BICOMMUTANT_SCALAR] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`; `b:B->bool`;
                 `a:B->B->A`]
    ENDOMORPHISM_POLY_MODULE_RING_CHARPOLY_GENERATORS) THEN
  ASM_REWRITE_TAC[ENDOMORPHISM_POLY_MODULE; SND]);;

let ENDOMORPHISM_POLY_MODULE_RING_CHARPOLY = prove
 (`!r G (e:A->B->B) h b (a:B->B->A) x.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) h /\
        FINITE b /\ b SUBSET group_carrier G /\
        module_span r (G,e) b = group_carrier G /\
        (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
        (!y. y IN b ==> h y = group_sum G b (\z. e (a z y) z)) /\
        x IN group_carrier G
        ==> SND(endomorphism_poly_module r (G,e) h) (ring_charpoly r b a) x =
            group_id G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`; `b:B->bool`;
                 `a:B->B->A`]
    ENDOMORPHISM_POLY_MODULE_RING_CHARPOLY_GENERATORS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`; `e:A->B->B`;
    `SND(endomorphism_poly_module r (G,(e:A->B->B)) h)
        (ring_charpoly r b (a:B->B->A))`;
    `\x:B. group_id (G:B group)`; `b:B->bool`]
    MODULE_HOMOMORPHISMS_EQ_ON_SPAN) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ENDOMORPHISM_POLY_MODULE_SCALAR;
               RING_CHARPOLY;
               REWRITE_RULE[FST] (ISPECL [`r:A ring`;
                  `(G:B group,(e:A->B->B))`; `(G:B group,(e:A->B->B))`]
                 MODULE_HOMOMORPHISM_ZERO)]);;

(* ------------------------------------------------------------------------- *)
(* Cayley-Hamilton. The characteristic polynomial of a matrix expressing h   *)
(* on the generators annihilates the module, and it acts as the sum of its   *)
(* coefficients times the powers of h. So an endomorphism of a module        *)
(* generated by a finite set b satisfies a monic polynomial of degree        *)
(* CARD b; and if h(M) is contained in jM for an ideal j, the coefficients   *)
(* below the leading one lie in j.                                           *)
(* ------------------------------------------------------------------------- *)

let MODULE_CAYLEY_HAMILTON_RING_CHARPOLY = prove
 (`!r G (e:A->B->B) h b (a:B->B->A).
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) h /\
        FINITE b /\ b SUBSET group_carrier G /\
        module_span r (G,e) b = group_carrier G /\
        (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
        (!y. y IN b ==> h y = group_sum G b (\z. e (a z y) z))
        ==> !x. x IN group_carrier G
                ==> group_sum G (0..CARD b)
                     (\i. e (coeff i (ring_charpoly r b a)) (ITER i h x)) =
                    group_id G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`;
                 `ring_charpoly r b (a:B->B->A)`; `CARD(b:B->bool)`; `x:B`]
    ENDOMORPHISM_POLY_MODULE_ACTION) THEN
  ASM_SIMP_TAC[RING_CHARPOLY; RING_CHARPOLY_DEG_COEFF; FST; SND] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC ENDOMORPHISM_POLY_MODULE_RING_CHARPOLY THEN
  ASM_REWRITE_TAC[]);;

let MODULE_CAYLEY_HAMILTON = prove
 (`!r G (e:A->B->B) h b.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) h /\
        FINITE b /\ b SUBSET group_carrier G /\
        module_span r (G,e) b = group_carrier G
        ==> ?c. c (CARD b) = ring_1 r /\ (!i. c i IN ring_carrier r) /\
                !x. x IN group_carrier G
                    ==> group_sum G (0..CARD b) (\i. e (c i) (ITER i h x)) =
                        group_id G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`; `b:B->bool`]
    MODULE_ENDOMORPHISM_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->B->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i. coeff i (ring_charpoly r b (a:B->B->A))` THEN
  MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `a:B->B->A`]
    RING_CHARPOLY_DEG_COEFF) THEN
  MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `a:B->B->A`] RING_CHARPOLY) THEN
  ASM_SIMP_TAC[POLY_RING; IN_ELIM_THM] THEN REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THEN
  TRY(ASM_SIMP_TAC[COEFF_IN_CARRIER; RING_POLYNOMIAL_IMP_POWERSERIES] THEN
      NO_TAC) THEN
  MATCH_MP_TAC MODULE_CAYLEY_HAMILTON_RING_CHARPOLY THEN ASM_REWRITE_TAC[]);;

let MODULE_CAYLEY_HAMILTON_IDEAL = prove
 (`!r G (e:A->B->B) h j b.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) h /\
        ring_ideal r j /\ FINITE b /\ b SUBSET group_carrier G /\
        module_span r (G,e) b = group_carrier G /\
        IMAGE h (group_carrier G) SUBSET
        module_ideal_product r (G,e) j (group_carrier G)
        ==> ?c. c (CARD b) = ring_1 r /\ (!i. c i IN ring_carrier r) /\
                (!i. i < CARD b ==> c i IN j) /\
                !x. x IN group_carrier G
                    ==> group_sum G (0..CARD b) (\i. e (c i) (ITER i h x)) =
                        group_id G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?a:B->B->A. !y. y IN b
                    ==> (!z. a z y IN j) /\
                        h y = group_sum G b (\z. (e:A->B->B) (a z y) z)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[]
     `(?a:B->B->A. P (\z y. a y z)) ==> (?a. P a)`) THEN
    REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `y:B` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_SPAN_REPRESENTATION THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `IMAGE (h:B->B) (group_carrier G) SUBSET
      module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y z. y IN b /\ z IN b ==> (a:B->B->A) y z IN ring_carrier r) /\
    (!y z. y IN b /\ z IN b ==> a y z IN j) /\
    (!y. y IN b ==> h y = group_sum G b (\z. (e:A->B->B) (a z y) z))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `\i. coeff i (ring_charpoly r b (a:B->B->A))` THEN
  MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `a:B->B->A`]
    RING_CHARPOLY_DEG_COEFF) THEN
  MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `a:B->B->A`] RING_CHARPOLY) THEN
  ASM_SIMP_TAC[POLY_RING; IN_ELIM_THM] THEN REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THEN
  TRY(ASM_SIMP_TAC[COEFF_IN_CARRIER; RING_POLYNOMIAL_IMP_POWERSERIES] THEN
      NO_TAC) THEN
  TRY(REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_CHARPOLY_COEFF_IDEAL THEN
      ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MATCH_MP_TAC MODULE_CAYLEY_HAMILTON_RING_CHARPOLY THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Trace, determinant and characteristic polynomial of an endomorphism of a  *)
(* free module of finite rank. For a module M over r with a finite basis b   *)
(* and an endomorphism f, write f y = sum_z a(z,y) z for y in b: the matrix  *)
(* is indexed by the basis set itself, as the determinants of                *)
(* Library/ring_det.ml are, and has the images of the basis vectors as its   *)
(* columns. module_trace r M f is the sum of the a(y,y), module_det r M f is *)
(* ring_det r b a and module_charpoly r M f is ring_charpoly r b a, each     *)
(* defined by choice over all finite bases; they are well defined since a    *)
(* change of basis conjugates the matrix. If M is no module or has no finite *)
(* basis, or f is no endomorphism of M, they are ring_0 r, ring_1 r and      *)
(* poly_1 r (MODULE_TRACE_UNDEFINED, MODULE_DET_UNDEFINED,                   *)
(* MODULE_CHARPOLY_UNDEFINED): so they always lie in the ring and in the     *)
(* polynomial ring, and the laws need no basis.                              *)
(*                                                                           *)
(* After the laws of the three come their values in the concrete cases: the  *)
(* free module on a finite set, the product with a matrix on the module of   *)
(* vectors, and the multiplication by an element of an algebra that is free  *)
(* of finite rank (algebra_trace and algebra_norm). The part ends with the   *)
(* functional pairings of such an algebra.                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Matrices of endomorphisms and change of basis. If f y = sum_z a(z,y) z    *)
(* and g y = sum_z a'(z,y) z for y in a finite set b, then f(g y) = sum_w    *)
(* (sum_z a(w,z) a'(z,y)) w: the matrix of f o g is the product of the       *)
(* matrix of f and that of g. For two finite bases b and c, the matrices p   *)
(* of the coordinates of c in b and q of those of b in c (by columns again)  *)
(* are mutually inverse, and the matrix of f in c is the product q a p. Two  *)
(* finite bases of a module over a nontrivial ring have the same size, so    *)
(* after reindexing along a bijection p and q are square mutually inverse    *)
(* matrices, and the characteristic polynomial of q a p is that of a         *)
(* (RING_CHARPOLY_REINDEX and RING_CHARPOLY_SIMILAR in Library/ring_det.ml); *)
(* over the trivial ring every polynomial is 0. So the characteristic        *)
(* polynomial of the matrix of f does not depend on the basis                *)
(* (MODULE_BASIS_MATRIX_CHARPOLY_EQ), and neither do its coefficients, among *)
(* them, up to sign, the trace and the determinant.                          *)
(* ------------------------------------------------------------------------- *)

let MODULE_ENDOMORPHISM_MATRIX_COMPOSE = prove
 (`!r G (e:A->B->B) f g b a a'.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) f /\
        FINITE b /\ b SUBSET group_carrier G /\
        (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
        (!y. y IN b ==> f y = group_sum G b (\z. e (a z y) z)) /\
        (!y z. y IN b /\ z IN b ==> a' y z IN ring_carrier r) /\
        (!y. y IN b ==> g y = group_sum G b (\z. e (a' z y) z))
        ==> !y. y IN b
                ==> f(g y) =
                    group_sum G b
                     (\w. e (ring_sum r b (\z. ring_mul r (a w z) (a' z y)))
                            w)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `(f:B->B) (group_sum G b (\z. (e:A->B->B) ((a':B->B->A) z y) z))` THEN
  CONJ_TAC THENL [AP_TERM_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                 `e:A->B->B`; `f:B->B`; `b:B->bool`; `\z. (a':B->B->A) z y`]
    MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum G b (\z. (e:A->B->B) ((a':B->B->A) z y)
      (group_sum G b (\w. e ((a:B->B->A) w z) w)))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`;
                 `b:B->bool`; `\z. (a':B->B->A) z y`;
                 `\z w. (a:B->B->A) w z`; `\w:B. w`]
    MODULE_GROUP_SUM_SMUL_EXPAND) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `w:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]);;

(* A matrix m of f on an injective family h i, i in k, gives a matrix a of f *)
(* on the set of the h i.                                                    *)
let MODULE_ENDOMORPHISM_MATRIX_REINDEX = prove
 (`!r (M:B group#(A->B->B)) f (h:K->B) k (m:K->K->A).
        module r M /\
        (!i j. i IN k /\ j IN k /\ h i = h j ==> i = j) /\
        (!i j. i IN k /\ j IN k ==> m i j IN ring_carrier r) /\
        (!j. j IN k
             ==> f(h j) = group_sum (FST M) k (\i. SND M (m i j) (h i)))
        ==> ?a. (!y z. y IN IMAGE h k /\ z IN IMAGE h k
                       ==> a y z IN ring_carrier r) /\
                (!y. y IN IMAGE h k
                     ==> f y = group_sum (FST M) (IMAGE h k)
                                (\z. SND M (a z y) z)) /\
                (!i j. i IN k /\ j IN k ==> a (h i) (h j) = m i j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP; PAIR]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `g:B->K` o
    GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE]) THEN
  EXISTS_TAC `\y z. (m:K->K->A) ((g:B->K) y) (g z)` THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[o_THM]);;

(* The conditions in the definitions of module_trace, module_det and         *)
(* module_charpoly below depend on f only through its values on the carrier. *)
let MODULE_ENDOMORPHISM_MATRIX_EQ = prove
 (`!r (M:B group#(A->B->B)) f g.
        (!x. x IN group_carrier(FST M) ==> f x = g x)
        ==> (module r M /\ finite_free_module r M /\
             module_homomorphism r (M,M) f <=>
             module r M /\ finite_free_module r M /\
             module_homomorphism r (M,M) g) /\
            (!b a. FINITE b /\ module_basis r M b /\
                   (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
                   (!y. y IN b
                        ==> f y =
                            group_sum (FST M) b (\z. SND M (a z y) z)) <=>
                   FINITE b /\ module_basis r M b /\
                   (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
                   (!y. y IN b
                        ==> g y =
                            group_sum (FST M) b (\z. SND M (a z y) z)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[MODULE_HOMOMORPHISM_EQ]; REPEAT GEN_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(m ==> (d <=> d')) ==> (p /\ m /\ c /\ d <=> p /\ m /\ c /\ d')`) THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[]);;

let MODULE_BASIS_CHANGE_INVERSE = prove
 (`!r G (e:A->B->B) b c p q.
        module r (G,e) /\ FINITE b /\ module_basis r (G,e) b /\
        FINITE c /\
        (!y z. y IN b /\ z IN c ==> p y z IN ring_carrier r) /\
        (!z y. z IN c /\ y IN b ==> q z y IN ring_carrier r) /\
        (!z. z IN c ==> z = group_sum G b (\y. e (p y z) y)) /\
        (!y. y IN b ==> y = group_sum G c (\z. e (q z y) z))
        ==> !y y'. y IN b /\ y' IN b
                   ==> ring_sum r c (\z. ring_mul r (p y z) (q z y')) =
                       if y = y' then ring_1 r else ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  MAP_EVERY X_GEN_TAC [`y:B`; `y':B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`;
    `\y'':B. ring_sum r c (\z. ring_mul r ((p:B->B->A) y'' z)
                                          ((q:B->B->A) z y'))`;
    `\y'':B. if y'' = y' then ring_1 r else ring_0 (r:A ring)`]
    MODULE_BASIS_COORDINATES_UNIQUE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RING_SUM] THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`;
                 `y':B`] MODULE_GROUP_SUM_DELTA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum G b
     (\y'':B. (e:A->B->B)
        (ring_sum r c (\z. ring_mul r ((q:B->B->A) z y')
                                      ((p:B->B->A) y'' z))) y'')` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y'':B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `c:B->bool`;
                 `b:B->bool`; `\z. (q:B->B->A) z y'`;
                 `\z y''. (p:B->B->A) y'' z`; `\y'':B. y''`]
    MODULE_GROUP_SUM_SMUL_EXPAND) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `group_sum G c (\z. (e:A->B->B) ((q:B->B->A) z y') z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let MODULE_BASIS_CHANGE = prove
 (`!r G (e:A->B->B) b c.
        module r (G,e) /\ FINITE b /\ module_basis r (G,e) b /\
        FINITE c /\ module_basis r (G,e) c
        ==> ?p q. (!y z. y IN b /\ z IN c ==> p y z IN ring_carrier r) /\
                  (!z y. z IN c /\ y IN b ==> q z y IN ring_carrier r) /\
                  (!z. z IN c ==> z = group_sum G b (\y. e (p y z) y)) /\
                  (!y. y IN b ==> y = group_sum G c (\z. e (q z y) z)) /\
                  (!y y'. y IN b /\ y' IN b
                          ==> ring_sum r c (\z. ring_mul r (p y z) (q z y')) =
                              if y = y' then ring_1 r else ring_0 r) /\
                  (!z z'. z IN c /\ z' IN c
                          ==> ring_sum r b (\y. ring_mul r (q z y) (p y z')) =
                              if z = z' then ring_1 r else ring_0 r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(b:B->bool) SUBSET group_carrier G /\ (c:B->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[MODULE_BASIS_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?p. !z. z IN c
            ==> (!y. y IN b ==> p y z IN ring_carrier r) /\
                z = group_sum G b (\y. (e:A->B->B) (p y z) y)`
  (X_CHOOSE_TAC `p:B->B->A`) THENL
   [MATCH_MP_TAC(MESON[]
     `(?p:B->B->A. P (\y z. p z y)) ==> (?p. P p)`) THEN
    REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`; `z:B`]
      MODULE_BASIS_COORDINATES) THEN
    ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?q. !y. y IN b
            ==> (!z. z IN c ==> q z y IN ring_carrier r) /\
                y = group_sum G c (\z. (e:A->B->B) (q z y) z)`
  (X_CHOOSE_TAC `q:B->B->A`) THENL
   [MATCH_MP_TAC(MESON[]
     `(?q:B->B->A. P (\z y. q y z)) ==> (?q. P q)`) THEN
    REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `c:B->bool`; `y:B`]
      MODULE_BASIS_COORDINATES) THEN
    ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`p:B->B->A`; `q:B->B->A`] THEN
  SUBGOAL_THEN
   `(!y z. y IN b /\ z IN c ==> (p:B->B->A) y z IN ring_carrier r) /\
    (!z y. z IN c /\ y IN b ==> (q:B->B->A) z y IN ring_carrier r) /\
    (!z. z IN c ==> z = group_sum G b (\y. (e:A->B->B) (p y z) y)) /\
    (!y. y IN b ==> y = group_sum G c (\z. (e:A->B->B) (q z y) z))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC MODULE_BASIS_CHANGE_INVERSE THEN
  MAP_EVERY EXISTS_TAC [`G:B group`; `e:A->B->B`] THEN ASM_REWRITE_TAC[]);;

let MODULE_BASIS_CHANGE_MATRIX = prove
 (`!r G (e:A->B->B) f b c p q a d.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) f /\
        FINITE b /\ b SUBSET group_carrier G /\
        FINITE c /\ module_basis r (G,e) c /\
        (!y z. y IN b /\ z IN c ==> p y z IN ring_carrier r) /\
        (!z y. z IN c /\ y IN b ==> q z y IN ring_carrier r) /\
        (!z. z IN c ==> z = group_sum G b (\y. e (p y z) y)) /\
        (!y. y IN b ==> y = group_sum G c (\z. e (q z y) z)) /\
        (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
        (!y. y IN b ==> f y = group_sum G b (\z. e (a z y) z)) /\
        (!y z. y IN c /\ z IN c ==> d y z IN ring_carrier r) /\
        (!y. y IN c ==> f y = group_sum G c (\z. e (d z y) z))
        ==> !z z'. z IN c /\ z' IN c
                   ==> d z z' =
                       ring_sum r b (\y'. ring_mul r
                         (ring_sum r b (\y. ring_mul r (q z y) (a y y')))
                         (p y' z'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  MAP_EVERY X_GEN_TAC [`z:B`; `z':B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `c:B->bool`;
    `\w:B. (d:B->B->A) w z'`;
    `\w. ring_sum r b (\y'. ring_mul r
            (ring_sum r b
              (\y. ring_mul r ((q:B->B->A) w y) ((a:B->B->A) y y')))
            ((p:B->B->A) y' z'))`] MODULE_BASIS_COORDINATES_UNIQUE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUM]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME `(z':B) IN c`) o SPEC `z':B` o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `d:B->B->A`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "group_sum")) (concl th))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `(f:B->B) (group_sum G b (\y'. (e:A->B->B) ((p:B->B->A) y' z') y'))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(z':B) IN c`) o SPEC `z':B` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `p:B->B->A`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_sum")) (concl th))) THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                 `e:A->B->B`; `f:B->B`; `b:B->bool`; `\y'. (p:B->B->A) y' z'`]
    MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum G b (\y'. (e:A->B->B) ((p:B->B->A) y' z')
      (group_sum G c
        (\w. e (ring_sum r b
                 (\y. ring_mul r ((a:B->B->A) y y') ((q:B->B->A) w y))) w)))`
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y':B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum G b (\y. (e:A->B->B) ((a:B->B->A) y y')
        (group_sum G c (\w. e ((q:B->B->A) w y) w)))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(y:B) IN b`) o SPEC `y:B` o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `q:B->B->A`)) (concl th) &&
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "group_sum")) (concl th))) THEN
      DISCH_THEN ACCEPT_TAC;
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`;
                     `c:B->bool`; `\y. (a:B->B->A) y y'`;
                     `\y w. (q:B->B->A) w y`; `\w:B. w`]
        MODULE_GROUP_SUM_SMUL_EXPAND) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`;
                 `c:B->bool`; `\y'. (p:B->B->A) y' z'`;
                 `\y' w. ring_sum r b
                          (\y. ring_mul r ((a:B->B->A) y y')
                                          ((q:B->B->A) w y))`;
                 `\w:B. w`]
    MODULE_GROUP_SUM_SMUL_EXPAND) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUM] THEN ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `w:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y':B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sum r b (\y. ring_mul r ((a:B->B->A) y y') ((q:B->B->A) w y)) =
    ring_sum r b (\y. ring_mul r (q w y) (a y y'))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_SUM]]);;

let MODULE_BASIS_MATRIX_CHARPOLY_EQ = prove
 (`!r G (e:A->B->B) f b a c d.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) f /\
        FINITE b /\ module_basis r (G,e) b /\
        FINITE c /\ module_basis r (G,e) c /\
        (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
        (!y. y IN b ==> f y = group_sum G b (\z. e (a z y) z)) /\
        (!y z. y IN c /\ z IN c ==> d y z IN ring_carrier r) /\
        (!y. y IN c ==> f y = group_sum G c (\z. e (d z y) z))
        ==> ring_charpoly r b a = ring_charpoly r c d`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `ring_1 r = ring_0 (r:A ring)` THENL
   [MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `a:B->B->A`] RING_CHARPOLY) THEN
    MP_TAC(ISPECL [`r:A ring`; `c:B->bool`; `d:B->B->A`] RING_CHARPOLY) THEN
    REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TRIVIAL_RING_POLY_0; TRIVIAL_RING_10];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(b:B->bool) SUBSET group_carrier G /\ (c:B->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_BASIS_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD(b:B->bool) = CARD(c:B->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_BASIS_FINITE_CARD; TRIVIAL_RING_10]; ALL_TAC] THEN
  MP_TAC(ISPECL [`b:B->bool`; `c:B->bool`] CARD_EQ_BIJECTIONS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:B->B`; `t:B->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x y. x IN b /\ y IN b ==> ((s:B->B) x = s y <=> x = y)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `c = IMAGE (s:B->B) b` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_CHARPOLY_REINDEX o rand o snd) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`;
                 `c:B->bool`] MODULE_BASIS_CHANGE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:B->B->A`; `q:B->B->A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`;
                 `b:B->bool`; `c:B->bool`; `p:B->B->A`; `q:B->B->A`;
                 `a:B->B->A`; `d:B->B->A`] MODULE_BASIS_CHANGE_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `ring_charpoly r b
     (\i j. ring_sum r b (\y'. ring_mul r
       (ring_sum r b (\y. ring_mul r ((q:B->B->A) ((s:B->B) i) y)
                                     ((a:B->B->A) y y')))
       ((p:B->B->A) y' (s j))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_CHARPOLY_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_CHARPOLY_SIMILAR THEN ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:B`; `j:B`] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (IMAGE (s:B->B) b)
      (\z. ring_mul r ((p:B->B->A) i z) ((q:B->B->A) z j))` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF];
    SUBGOAL_THEN `IMAGE (s:B->B) b = c` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Trace, determinant and characteristic polynomial of an endomorphism f of  *)
(* a free module of finite rank: those of its matrix in a finite basis. The  *)
(* characteristic polynomial of the matrix does not depend on the basis      *)
(* (MODULE_BASIS_MATRIX_CHARPOLY_EQ above). The trace of the matrix is minus *)
(* the coefficient of degree n - 1 of its characteristic polynomial (n the   *)
(* rank; over the trivial ring and for n = 0 it is 0), and the determinant   *)
(* of the matrix is (-1)^n times the constant coefficient                    *)
(* (RING_CHARPOLY_COEFF_0 in Library/ring_det.ml; over the trivial ring      *)
(* every determinant is 0): so they do not depend on the basis either.       *)
(* module_trace, module_det and module_charpoly are defined by choice, as    *)
(* the value common to all finite bases b and all matrices a of f in b       *)
(* (MODULE_TRACE_BASIS, MODULE_DET_BASIS, MODULE_CHARPOLY_BASIS), and f has  *)
(* a matrix in each finite basis, with these three values                    *)
(* (MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS).                                *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_MATRIX_TRACE_EQ = prove
 (`!r G (e:A->B->B) f b a c d.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) f /\
        FINITE b /\ module_basis r (G,e) b /\
        FINITE c /\ module_basis r (G,e) c /\
        (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
        (!y. y IN b ==> f y = group_sum G b (\z. e (a z y) z)) /\
        (!y z. y IN c /\ z IN c ==> d y z IN ring_carrier r) /\
        (!y. y IN c ==> f y = group_sum G c (\z. e (d z y) z))
        ==> ring_sum r b (\y. a y y) = ring_sum r c (\y. d y y)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `trivial_ring(r:A ring)` THENL
   [MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `\y. (a:B->B->A) y y`]
      RING_SUM) THEN
    MP_TAC(ISPECL [`r:A ring`; `c:B->bool`; `\y. (d:B->B->A) y y`]
      RING_SUM) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[trivial_ring]) THEN
    ASM_SIMP_TAC[IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(c:B->bool) = CARD(b:B->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_BASIS_FINITE_CARD]; ALL_TAC] THEN
  ASM_CASES_TAC `b:B->bool = {}` THENL
   [SUBGOAL_THEN `c:B->bool = {}` SUBST1_TAC THENL
     [ASM_MESON_TAC[CARD_EQ_0; CARD_CLAUSES];
      ASM_REWRITE_TAC[RING_SUM_CLAUSES]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c:B->bool = {})` ASSUME_TAC THENL
   [ASM_MESON_TAC[CARD_EQ_0; CARD_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `b:B->bool`;
                 `a:B->B->A`; `c:B->bool`; `d:B->B->A`]
    MODULE_BASIS_MATRIX_CHARPOLY_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    AP_TERM `coeff (CARD(c:B->bool) - 1):((1->num)->A)->A`) THEN
  ASM_SIMP_TAC[RING_CHARPOLY_COEFF_TRACE] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_CHARPOLY_COEFF_TRACE; RING_NEG_EQ; RING_SUM]);;

let module_trace = new_definition
 `module_trace (r:A ring) (M:B group#(A->B->B)) (f:B->B) =
        if module r M /\ finite_free_module r M /\
           module_homomorphism r (M,M) f
        then @t. !b a. FINITE b /\ module_basis r M b /\
                       (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
                       (!y. y IN b
                            ==> f y =
                                group_sum (FST M) b (\z. SND M (a z y) z))
                       ==> ring_sum r b (\y. a y y) = t
        else ring_0 r`;;

let MODULE_TRACE_BASIS = prove
 (`!r (M:B group#(A->B->B)) f b a.
        module r M /\ module_homomorphism r (M,M) f /\
        FINITE b /\ module_basis r M b /\
        (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
        (!y. y IN b ==> f y = group_sum (FST M) b (\z. SND M (a z y) z))
        ==> module_trace r M f = ring_sum r b (\y. a y y)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `b:B->bool`;
    `a:B->B->A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `finite_free_module r (G:B group,e:A->B->B)` ASSUME_TAC THENL
   [REWRITE_TAC[finite_free_module] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[module_trace; FST; SND] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN GEN_TAC THEN REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPECL [`b:B->bool`; `a:B->B->A`]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN REPEAT STRIP_TAC] THEN
  MATCH_MP_TAC MODULE_BASIS_MATRIX_TRACE_EQ THEN
  MAP_EVERY EXISTS_TAC [`G:B group`; `e:A->B->B`; `f:B->B`] THEN
  ASM_REWRITE_TAC[]);;

let MODULE_BASIS_MATRIX_DET_EQ = prove
 (`!r G (e:A->B->B) f b a c d.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) f /\
        FINITE b /\ module_basis r (G,e) b /\
        FINITE c /\ module_basis r (G,e) c /\
        (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
        (!y. y IN b ==> f y = group_sum G b (\z. e (a z y) z)) /\
        (!y z. y IN c /\ z IN c ==> d y z IN ring_carrier r) /\
        (!y. y IN c ==> f y = group_sum G c (\z. e (d z y) z))
        ==> ring_det r b a = ring_det r c d`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `trivial_ring(r:A ring)` THENL
   [MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `a:B->B->A`] RING_DET) THEN
    MP_TAC(ISPECL [`r:A ring`; `c:B->bool`; `d:B->B->A`] RING_DET) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[trivial_ring]) THEN
    ASM_SIMP_TAC[IN_SING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `b:B->bool`;
                 `a:B->B->A`; `c:B->bool`; `d:B->B->A`]
    MODULE_BASIS_MATRIX_CHARPOLY_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `coeff 0:((1->num)->A)->A`) THEN
  ASM_SIMP_TAC[RING_CHARPOLY_COEFF_0] THEN
  SUBGOAL_THEN `CARD(c:B->bool) = CARD(b:B->bool)` SUBST1_TAC THENL
   [ASM_MESON_TAC[MODULE_BASIS_FINITE_CARD]; ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC RING_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `ring_pow r (ring_neg r (ring_1(r:A ring))) (CARD(b:B->bool))`] THEN
  ASM_SIMP_TAC[RING_DET; RING_UNIT_IMP_REGULAR; RING_UNIT_POW; RING_UNIT_NEG;
               RING_UNIT_1]);;

let module_det = new_definition
 `module_det (r:A ring) (M:B group#(A->B->B)) (f:B->B) =
        if module r M /\ finite_free_module r M /\
           module_homomorphism r (M,M) f
        then @d. !b a. FINITE b /\ module_basis r M b /\
                       (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
                       (!y. y IN b
                            ==> f y =
                                group_sum (FST M) b (\z. SND M (a z y) z))
                       ==> ring_det r b a = d
        else ring_1 r`;;

let MODULE_DET_BASIS = prove
 (`!r (M:B group#(A->B->B)) f b a.
        module r M /\ module_homomorphism r (M,M) f /\
        FINITE b /\ module_basis r M b /\
        (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
        (!y. y IN b ==> f y = group_sum (FST M) b (\z. SND M (a z y) z))
        ==> module_det r M f = ring_det r b a`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `b:B->bool`;
    `a:B->B->A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `finite_free_module r (G:B group,e:A->B->B)` ASSUME_TAC THENL
   [REWRITE_TAC[finite_free_module] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[module_det; FST; SND] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN GEN_TAC THEN REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPECL [`b:B->bool`; `a:B->B->A`]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN REPEAT STRIP_TAC] THEN
  MATCH_MP_TAC MODULE_BASIS_MATRIX_DET_EQ THEN
  MAP_EVERY EXISTS_TAC [`G:B group`; `e:A->B->B`; `f:B->B`] THEN
  ASM_REWRITE_TAC[]);;

let module_charpoly = new_definition
 `module_charpoly (r:A ring) (M:B group#(A->B->B)) (f:B->B) =
        if module r M /\ finite_free_module r M /\
           module_homomorphism r (M,M) f
        then @p. !b a. FINITE b /\ module_basis r M b /\
                       (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
                       (!y. y IN b
                            ==> f y =
                                group_sum (FST M) b (\z. SND M (a z y) z))
                       ==> ring_charpoly r b a = p
        else poly_1 r`;;

let MODULE_CHARPOLY_BASIS = prove
 (`!r (M:B group#(A->B->B)) f b a.
        module r M /\ module_homomorphism r (M,M) f /\
        FINITE b /\ module_basis r M b /\
        (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
        (!y. y IN b ==> f y = group_sum (FST M) b (\z. SND M (a z y) z))
        ==> module_charpoly r M f = ring_charpoly r b a`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `b:B->bool`;
    `a:B->B->A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `finite_free_module r (G:B group,e:A->B->B)` ASSUME_TAC THENL
   [REWRITE_TAC[finite_free_module] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[module_charpoly; FST; SND] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN GEN_TAC THEN REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPECL [`b:B->bool`; `a:B->B->A`]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN REPEAT STRIP_TAC] THEN
  MATCH_MP_TAC MODULE_BASIS_MATRIX_CHARPOLY_EQ THEN
  MAP_EVERY EXISTS_TAC [`G:B group`; `e:A->B->B`; `f:B->B`] THEN
  ASM_REWRITE_TAC[]);;

let MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS = prove
 (`!r (M:B group#(A->B->B)) f b.
        module r M /\ module_homomorphism r (M,M) f /\
        FINITE b /\ module_basis r M b
        ==> ?a. (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier r) /\
                (!y. y IN b
                     ==> f y = group_sum (FST M) b (\z. SND M (a z y) z)) /\
                module_trace r M f = ring_sum r b (\y. a y y) /\
                module_det r M f = ring_det r b a /\
                module_charpoly r M f = ring_charpoly r b a`,
  REWRITE_TAC[module_basis; module_independent] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `f:B->B`; `b:B->bool`]
    (MODULE_VAR_RULE MODULE_ENDOMORPHISM_MATRIX_EXISTS)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE_BASIS; MATCH_MP_TAC MODULE_DET_BASIS;
    MATCH_MP_TAC MODULE_CHARPOLY_BASIS] THEN
  ASM_REWRITE_TAC[module_basis; module_independent]);;

(* ------------------------------------------------------------------------- *)
(* Trace. For a basis given as an injective family h i, i in k, with         *)
(* f(h j) = sum_i m(i,j) h i, the trace is the sum of the m(i,i)             *)
(* (MODULE_TRACE_INDEXED_BASIS). It lies in the ring, only depends on f on   *)
(* the carrier, is linear (a module homomorphism from hom_module r (M,M) to  *)
(* r: MODULE_HOMOMORPHISM_MODULE_TRACE), takes the identity to the rank (as  *)
(* an element of r), satisfies tr(f o g) = tr(g o f) and is preserved by an  *)
(* isomorphism M -> N carrying f to g (MODULE_TRACE_ISOMORPHISM, proved with *)
(* the characteristic polynomial below). The trace of a finite sum of        *)
(* endomorphisms is the sum of the traces, and a projection onto s along a   *)
(* complement t has trace the rank of s, its matrix in a basis made of bases *)
(* of s and t being the identity on the basis of s and 0 on that of t. The   *)
(* endomorphism that fixes one vector of a finite basis and kills the others *)
(* has trace 1 (MODULE_TRACE_RANK_ONE). The trace of the tensor product of   *)
(* two endomorphisms of free modules of finite rank is the product of their  *)
(* traces (MODULE_TRACE_TENSOR_MODULE_MAP). Outside the modules that are     *)
(* free of finite rank module_trace is 0 by convention                       *)
(* (MODULE_TRACE_UNDEFINED). So it is not the trace of an endomorphism of a  *)
(* finitely generated projective module: over the product of two fields the  *)
(* identity of the ideal generated by (1,0) has that trace (1,0), and        *)
(* module_trace gives 0. A trace for projective modules must agree with this *)
(* one where the module is free of finite rank.                              *)
(* ------------------------------------------------------------------------- *)

let MODULE_TRACE_INDEXED_BASIS = prove
 (`!r (M:B group#(A->B->B)) f (h:K->B) k (m:K->K->A).
        module r M /\ module_homomorphism r (M,M) f /\
        FINITE k /\ module_basis r M (IMAGE h k) /\
        (!i j. i IN k /\ j IN k /\ h i = h j ==> i = j) /\
        (!i j. i IN k /\ j IN k ==> m i j IN ring_carrier r) /\
        (!j. j IN k
             ==> f(h j) = group_sum (FST M) k (\i. SND M (m i j) (h i)))
        ==> module_trace r M f = ring_sum r k (\i. m i i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULE_ENDOMORPHISM_MATRIX_REINDEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->B->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `f:B->B`;
                 `IMAGE (h:K->B) k`; `a:B->B->A`] MODULE_TRACE_BASIS) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[o_THM]);;

let MODULE_TRACE_UNDEFINED = prove
 (`!r (M:B group#(A->B->B)) f.
        ~(module r M /\ finite_free_module r M /\
          module_homomorphism r (M,M) f)
        ==> module_trace r M f = ring_0 r`,
  SIMP_TAC[module_trace]);;

let MODULE_TRACE = prove
 (`!r (M:B group#(A->B->B)) f. module_trace r M f IN ring_carrier r`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC
   `module r (M:B group#(A->B->B)) /\ finite_free_module r M /\
    module_homomorphism r (M,M) (f:B->B)`
  THENL [ALL_TAC; ASM_SIMP_TAC[MODULE_TRACE_UNDEFINED; RING_0]] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [finite_free_module]) ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[RING_SUM]);;

let MODULE_TRACE_EQ = prove
 (`!r (M:B group#(A->B->B)) f g.
        (!x. x IN group_carrier(FST M) ==> f x = g x)
        ==> module_trace r M f = module_trace r M g`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    REWRITE_TAC[module_trace; MATCH_MP MODULE_ENDOMORPHISM_MATRIX_EQ th]));;

let MODULE_TRACE_ID = prove
 (`!r (M:B group#(A->B->B)) b.
        module r M /\ FINITE b /\ module_basis r M b
        ==> module_trace r M (\x. x) = ring_of_num r (CARD b)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `\x:B. x`; `b:B->bool`;
                 `\y z:B. if y = z then ring_1 r else ring_0 (r:A ring)`]
    MODULE_TRACE_BASIS) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID; FST; SND] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_GROUP_SUM_DELTA] THEN MESON_TAC[RING_0; RING_1];
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_SUM_CONST; RING_1; RING_MUL_RID; RING_OF_NUM]]);;

let MODULE_TRACE_ADD = prove
 (`!r (M:B group#(A->B->B)) f g.
        module_homomorphism r (M,M) f /\ module_homomorphism r (M,M) g
        ==> module_trace r M (\x. group_mul (FST M) (f x) (g x)) =
            ring_add r (module_trace r M f) (module_trace r M g)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `g:B->B`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `module r (G:B group,e:A->B->B)` THENL
   [ALL_TAC; ASM_SIMP_TAC[MODULE_TRACE_UNDEFINED; RING_ADD_LZERO; RING_0]] THEN
  ASM_CASES_TAC `finite_free_module r (G:B group,e:A->B->B)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [finite_free_module]);
    ASM_SIMP_TAC[MODULE_TRACE_UNDEFINED; RING_ADD_LZERO; RING_0]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `g:B->B`; `b:B->bool`]
    MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`]
    MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[FST; SND; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `a:B->B->A` THEN STRIP_TAC THEN
  X_GEN_TAC `a':B->B->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`;
    `\x. group_mul G ((f:B->B) x) ((g:B->B) x)`; `b:B->bool`;
    `\y z. ring_add r ((a:B->B->A) y z) ((a':B->B->A) y z)`]
    MODULE_TRACE_BASIS) THEN
  ASM_SIMP_TAC[FST; SND; RING_ADD; MODULE_HOMOMORPHISM_GROUP_MUL;
               MODULE_GROUP_SUM_SMUL_ADD; RING_SUM_ADD]);;

let MODULE_TRACE_SMUL = prove
 (`!r (M:B group#(A->B->B)) f c.
        module_homomorphism r (M,M) f /\ c IN ring_carrier r
        ==> module_trace r M (\x. SND M c (f x)) =
            ring_mul r c (module_trace r M f)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `c:A`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `module r (G:B group,e:A->B->B)` THENL
   [ALL_TAC; ASM_SIMP_TAC[MODULE_TRACE_UNDEFINED; RING_MUL_RZERO]] THEN
  ASM_CASES_TAC `finite_free_module r (G:B group,e:A->B->B)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [finite_free_module]);
    ASM_SIMP_TAC[MODULE_TRACE_UNDEFINED; RING_MUL_RZERO]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  SUBGOAL_THEN `!y:B. y IN b ==> y IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`]
    MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->B->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`; `\x. (e:A->B->B) c ((f:B->B) x)`;
    `b:B->bool`; `\y z. ring_mul r c ((a:B->B->A) y z)`]
    MODULE_TRACE_BASIS) THEN
  ASM_SIMP_TAC[FST; SND; RING_MUL; RING_SUM_LMUL] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `(G:B group,e:A->B->B)` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR];
    X_GEN_TAC `y:B` THEN DISCH_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MODULE_SMUL_GROUP_SUM o
    lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  ANTS_TAC THENL [MODULE_ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[]);;

let MODULE_TRACE_ZERO = prove
 (`!r (M:B group#(A->B->B)).
        module_trace r M (\x. group_id(FST M)) = ring_0 r`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  ASM_CASES_TAC `module r (G:B group,e:A->B->B)` THENL
   [ALL_TAC; ASM_SIMP_TAC[MODULE_TRACE_UNDEFINED]] THEN
  TRANS_TAC EQ_TRANS
   `module_trace r (G:B group,e:A->B->B) (\x. e (ring_0 r) x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `\x:B. x`;
                 `ring_0(r:A ring)`] MODULE_TRACE_SMUL) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_ID; RING_0; SND] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_LZERO THEN
  REWRITE_TAC[MODULE_TRACE]);;

let MODULE_TRACE_GROUP_SUM = prove
 (`!r (M:B group#(A->B->B)) (f:K->B->B) k.
        FINITE k /\
        (!i. i IN k ==> module_homomorphism r (M,M) (f i))
        ==> module_trace r M (\x. group_sum (FST M) k (\i. f i x)) =
            ring_sum r k (\i. module_trace r M (f i))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:K->B->B`; `k:K->bool`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `module r (G:B group,e:A->B->B)` THENL
   [ALL_TAC; ASM_SIMP_TAC[MODULE_TRACE_UNDEFINED; RING_SUM_0]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  UNDISCH_TAC
   `!i. i IN k
        ==> module_homomorphism (r:A ring) ((G:B group,e:A->B->B),(G,e))
             ((f:K->B->B) i)` THEN
  UNDISCH_TAC `FINITE(k:K->bool)` THEN
  SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_SUM_CLAUSES_EXISTS; RING_SUM_CLAUSES] THEN
    DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
      MODULE_TRACE_ZERO) THEN
    REWRITE_TAC[FST];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:K`; `k:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `(G:B group,e:A->B->B)`; `f:K->B->B`; `k:K->bool`]
    MODULE_HOMOMORPHISM_GROUP_SUM_POINTWISE) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM (ASSUME
   `module_homomorphism (r:A ring) ((G:B group,e:A->B->B),(G,e))
     ((f:K->B->B) j)`)) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `module_trace r (G:B group,e:A->B->B)
     (\x. group_mul G ((f:K->B->B) j x) (group_sum G k (\i. f i x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
    REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
      lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `(f:K->B->B) j`;
                 `\x. group_sum G k (\i. (f:K->B->B) i x)`]
    MODULE_TRACE_ADD) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; MODULE_TRACE]);;

let MODULE_HOMOMORPHISM_MODULE_TRACE = prove
 (`!r (M:B group#(A->B->B)).
        module_homomorphism r (hom_module r (M,M),ring_module r)
          (module_trace r M)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; ring_module; FST; SND;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE; MODULE_TRACE] THEN
  ASM_CASES_TAC `module r (M:B group#(A->B->B))` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[MODULE_TRACE_UNDEFINED; RING_ADD_LZERO; RING_MUL_RZERO;
                 RING_0]] THEN
  ASM_SIMP_TAC[HOM_MODULE; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:B->B`; `g:B->B`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `module_trace r (M:B group#(A->B->B))
        (\x. group_mul (FST M) ((f:B->B) x) (g x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN SIMP_TAC[RESTRICTION];
      MATCH_MP_TAC MODULE_TRACE_ADD THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`c:A`; `f:B->B`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `module_trace r (M:B group#(A->B->B)) (\x. SND M c ((f:B->B) x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN SIMP_TAC[RESTRICTION];
      MATCH_MP_TAC MODULE_TRACE_SMUL THEN ASM_REWRITE_TAC[]]]);;

let MODULE_TRACE_COMPOSE_SYM = prove
 (`!r (M:B group#(A->B->B)) f g.
        module_homomorphism r (M,M) f /\ module_homomorphism r (M,M) g
        ==> module_trace r M (f o g) = module_trace r M (g o f)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `g:B->B`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `module r (G:B group,e:A->B->B)` THENL
   [ALL_TAC; ASM_SIMP_TAC[MODULE_TRACE_UNDEFINED]] THEN
  ASM_CASES_TAC `finite_free_module r (G:B group,e:A->B->B)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [finite_free_module]);
    ASM_SIMP_TAC[MODULE_TRACE_UNDEFINED]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `g:B->B`; `b:B->bool`]
    MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`]
    MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[FST; SND; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `a:B->B->A` THEN STRIP_TAC THEN
  X_GEN_TAC `a':B->B->A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`; `(g:B->B) o (f:B->B)`; `b:B->bool`;
    `\y w. ring_sum r b (\z. ring_mul r ((a':B->B->A) y z) ((a:B->B->A) z w))`]
    MODULE_TRACE_BASIS) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`; `(f:B->B) o (g:B->B)`; `b:B->bool`;
    `\y w. ring_sum r b (\z. ring_mul r ((a:B->B->A) y z) ((a':B->B->A) z w))`]
    MODULE_TRACE_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND; o_THM; RING_SUM] THEN
  REPLICATE_TAC 2 (ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(G:B group,e:A->B->B)` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_ENDOMORPHISM_MATRIX_COMPOSE THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]);;

let MODULE_TRACE_PROJECTION = prove
 (`!r (M:B group#(A->B->B)) p s t bs.
        module r M /\ module_homomorphism r (M,M) p /\
        submodule r M s /\ submodule r M t /\
        s INTER t = {group_id(FST M)} /\
        group_setmul (FST M) s t = group_carrier(FST M) /\
        (!x. x IN s ==> p x = x) /\ (!x. x IN t ==> p x = group_id(FST M)) /\
        FINITE bs /\ module_basis r (module_on M s) bs /\
        finite_free_module r (module_on M t)
        ==> module_trace r M p = ring_of_num r (CARD bs)`,
  REWRITE_TAC[FORALL_PAIR_THM; module_on; finite_free_module; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `V:B group`; `e:A->B->B`; `p:B->B`; `s:B->bool`;
    `t:B->bool`; `bs:B->bool`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `bt:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `s:B->bool`;
                 `t:B->bool`; `bs:B->bool`; `bt:B->bool`]
    MODULE_BASIS_UNION_COMPLEMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `s:B->bool`;
                 `bs:B->bool`] MODULE_BASIS_SUBMODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `t:B->bool`;
                 `bt:B->bool`] MODULE_BASIS_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(V:B group,e:A->B->B)`; `p:B->B`; `bs UNION bt:B->bool`;
    `\z y:B. if y IN bs then if z = y then ring_1 r else ring_0 r
             else ring_0 (r:A ring)`] MODULE_TRACE_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND; FINITE_UNION] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
      REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN ASM_CASES_TAC `(y:B) IN bs` THEN
    ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC MODULE_GROUP_SUM_DELTA THEN
      ASM_REWRITE_TAC[FINITE_UNION];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:B) IN bt` ASSUME_TAC THENL
     [UNDISCH_TAC `(y:B) IN bs UNION bt` THEN
      UNDISCH_TAC `~((y:B) IN bs)` THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_SUM_EQ_ID THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(z:B) IN group_carrier V` ASSUME_TAC THENL
     [UNDISCH_TAC `(bs UNION bt:B->bool) SUBSET group_carrier V` THEN
      UNDISCH_TAC `(z:B) IN bs UNION bt` THEN SET_TAC[];
      MODULE_ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
  REWRITE_TAC[SET_RULE `{x:B | x IN s UNION t /\ x IN s} = s`] THEN
  ASM_SIMP_TAC[RING_SUM_CONST; RING_1; RING_MUL_RID; RING_OF_NUM]);;

let MODULE_TRACE_RANK_ONE = prove
 (`!r (M:B group#(A->B->B)) b f y.
        module r M /\ FINITE b /\ module_basis r M b /\
        module_homomorphism r (M,M) f /\ y IN b /\
        (!z. z IN b ==> f z = if z = y then y else group_id(FST M))
        ==> module_trace r M f = ring_1 r`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`; `f:B->B`; `y:B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`;
                 `\w z:B. if w = y /\ z = y then ring_1 r
                          else ring_0 (r:A ring)`] MODULE_TRACE_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THENL
     [MATCH_MP_TAC MODULE_GROUP_SUM_DELTA THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_SUM_EQ_ID THEN X_GEN_TAC `w:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `(w:B) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; MODULE_ASM_SIMP_TAC[]]];
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_1]]);;

let MODULE_TRACE_TENSOR_MODULE_MAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) u v.
        module r M /\ module r N /\
        finite_free_module r M /\ finite_free_module r N /\
        module_homomorphism r (M,M) u /\ module_homomorphism r (N,N) v
        ==> module_trace r (tensor_module r (M,N))
             (tensor_module_map r (M,N) (M,N) u v) =
            ring_mul r (module_trace r M u) (module_trace r N v)`,
  REWRITE_TAC[finite_free_module] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:C->bool` STRIP_ASSUME_TAC)
      STRIP_ASSUME_TAC)))) THEN
  ASM_CASES_TAC `trivial_ring(r:A ring)` THENL
   [SUBGOAL_THEN `!z:A. z IN ring_carrier r ==> z = ring_0 r` ASSUME_TAC THENL
     [UNDISCH_TAC `trivial_ring(r:A ring)` THEN
      REWRITE_TAC[trivial_ring] THEN SET_TAC[];
      TRANS_TAC EQ_TRANS `ring_0 r:A` THEN
      CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN SIMP_TAC[RING_MUL; MODULE_TRACE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `u:B->B`; `v:C->C`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "map")) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `b:B->bool`; `c:C->bool`] MODULE_BASIS_TENSOR_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")) THEN
  SUBGOAL_THEN
   `module_basis r (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))
     (IMAGE (\p. pure_tensor r (M,N) (FST p) (SND p))
            ((b:B->bool) CROSS (c:C->bool)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (\p. pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C))
                  (FST p) (SND p)) ((b:B->bool) CROSS (c:C->bool)) =
      {pure_tensor r (M,N) x y | x IN b /\ y IN c}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM;
                  IN_CROSS] THEN MESON_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `b SUBSET group_carrier(FST(M:B group#(A->B->B))) /\
                c SUBSET group_carrier(FST(N:C group#(A->C->C)))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_VAR_RULE MODULE_BASIS_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `v:C->C`; `c:C->bool`]
    MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `u:B->B`; `b:B->bool`]
    MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `a:B->B->A` THEN STRIP_TAC THEN
  X_GEN_TAC `d:C->C->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    `tensor_module_map r (M:B group#(A->B->B),N:C group#(A->C->C)) (M,N)
       u v`;
    `\p. pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C))
           (FST p) (SND p)`;
    `(b:B->bool) CROSS (c:C->bool)`;
    `\p q. ring_mul (r:A ring) ((a:B->B->A) (FST p) (FST q))
                               ((d:C->C->A) (SND p) (SND q))`]
    MODULE_TRACE_INDEXED_BASIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_CROSS THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[PAIR_EQ] THEN USE_THEN "inj" MP_TAC THEN MESON_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
      CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`y:B`; `z:C`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(y:B) IN group_carrier(FST(M:B group#(A->B->B))) /\
                    (z:C) IN group_carrier(FST(N:C group#(A->C->C)))`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REMOVE_THEN "inj" (K ALL_TAC) THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
        `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
        `pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C))`;
        `b:B->bool`; `c:C->bool`; `\y':B. (a:B->B->A) y' y`;
        `\z':C. (d:C->C->A) z' z`]
        MODULE_BILINEAR_GROUP_SUM_SMUL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
        ASM_SIMP_TAC[MODULE_BILINEAR_PURE_TENSOR];
        REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM]];
    DISCH_THEN SUBST1_TAC THEN REMOVE_THEN "inj" (K ALL_TAC)] THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r b (\y. ring_sum r c (\z. ring_mul (r:A ring)
                    ((a:B->B->A) y y) ((d:C->C->A) z z)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `\y:B. (c:C->bool)`;
                   `\y z. ring_mul (r:A ring) ((a:B->B->A) y y)
                                              ((d:C->C->A) z z)`]
      RING_SUM_SUM_PRODUCT) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM CROSS] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM];
    ASM_SIMP_TAC[RING_SUM_LMUL; RING_SUM_RMUL; RING_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* Determinant. For a basis given as an injective family the determinant is  *)
(* that of the matrix on the index set (MODULE_DET_INDEXED_BASIS). The       *)
(* determinant lies in the ring, that of the identity is 1,                  *)
(* det(f o g) = det f det g, it is a unit exactly when f is an isomorphism   *)
(* (MODULE_DET_UNIT), and it is preserved by an isomorphism M -> N carrying  *)
(* f to g (MODULE_DET_ISOMORPHISM, proved with the characteristic polynomial *)
(* below).                                                                   *)
(* ------------------------------------------------------------------------- *)

let MODULE_DET_INDEXED_BASIS = prove
 (`!r (M:B group#(A->B->B)) f (h:K->B) k (m:K->K->A).
        module r M /\ module_homomorphism r (M,M) f /\
        FINITE k /\ module_basis r M (IMAGE h k) /\
        (!i j. i IN k /\ j IN k /\ h i = h j ==> i = j) /\
        (!i j. i IN k /\ j IN k ==> m i j IN ring_carrier r) /\
        (!j. j IN k
             ==> f(h j) = group_sum (FST M) k (\i. SND M (m i j) (h i)))
        ==> module_det r M f = ring_det r k m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULE_ENDOMORPHISM_MATRIX_REINDEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->B->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `f:B->B`;
                 `IMAGE (h:K->B) k`; `a:B->B->A`] MODULE_DET_BASIS) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_REINDEX o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_DET_EQ THEN ASM_SIMP_TAC[]);;

let MODULE_DET_UNDEFINED = prove
 (`!r (M:B group#(A->B->B)) f.
        ~(module r M /\ finite_free_module r M /\
          module_homomorphism r (M,M) f)
        ==> module_det r M f = ring_1 r`,
  SIMP_TAC[module_det]);;

let MODULE_DET = prove
 (`!r (M:B group#(A->B->B)) f. module_det r M f IN ring_carrier r`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC
   `module r (M:B group#(A->B->B)) /\ finite_free_module r M /\
    module_homomorphism r (M,M) (f:B->B)`
  THENL [ALL_TAC; ASM_SIMP_TAC[MODULE_DET_UNDEFINED; RING_1]] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [finite_free_module]) ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[RING_DET]);;

let MODULE_DET_EQ = prove
 (`!r (M:B group#(A->B->B)) f g.
        (!x. x IN group_carrier(FST M) ==> f x = g x)
        ==> module_det r M f = module_det r M g`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    REWRITE_TAC[module_det; MATCH_MP MODULE_ENDOMORPHISM_MATRIX_EQ th]));;

let MODULE_DET_ID = prove
 (`!r (M:B group#(A->B->B)). module_det r M (\x. x) = ring_1 r`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  ASM_CASES_TAC `module r (G:B group,e:A->B->B)` THENL
   [ALL_TAC; ASM_SIMP_TAC[MODULE_DET_UNDEFINED]] THEN
  ASM_CASES_TAC `finite_free_module r (G:B group,e:A->B->B)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [finite_free_module]);
    ASM_SIMP_TAC[MODULE_DET_UNDEFINED]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `\x:B. x`; `b:B->bool`;
                 `\y z:B. if y = z then ring_1 r else ring_0 (r:A ring)`]
    MODULE_DET_BASIS) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID; FST; SND] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_GROUP_SUM_DELTA] THEN MESON_TAC[RING_0; RING_1];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_DET_I]]);;

let MODULE_DET_COMPOSE = prove
 (`!r (M:B group#(A->B->B)) f g.
        module_homomorphism r (M,M) f /\ module_homomorphism r (M,M) g
        ==> module_det r M (f o g) =
            ring_mul r (module_det r M f) (module_det r M g)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `g:B->B`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `module r (G:B group,e:A->B->B)` THENL
   [ALL_TAC; ASM_SIMP_TAC[MODULE_DET_UNDEFINED; RING_MUL_LID; RING_1]] THEN
  ASM_CASES_TAC `finite_free_module r (G:B group,e:A->B->B)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [finite_free_module]);
    ASM_SIMP_TAC[MODULE_DET_UNDEFINED; RING_MUL_LID; RING_1]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `g:B->B`; `b:B->bool`]
    MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`]
    MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[FST; SND; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `a:B->B->A` THEN STRIP_TAC THEN
  X_GEN_TAC `a':B->B->A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`; `(f:B->B) o (g:B->B)`; `b:B->bool`;
    `\y w. ring_sum r b (\z. ring_mul r ((a:B->B->A) y z) ((a':B->B->A) z w))`]
    MODULE_DET_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND; o_THM; RING_SUM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(G:B group,e:A->B->B)` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_ENDOMORPHISM_MATRIX_COMPOSE THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_DET_MUL THEN ASM_REWRITE_TAC[]);;

let MODULE_DET_UNIT = prove
 (`!r (M:B group#(A->B->B)) f.
        module r M /\ finite_free_module r M /\
        module_homomorphism r (M,M) f
        ==> (ring_unit r (module_det r M f) <=>
             module_isomorphism r (M,M) f)`,
  REWRITE_TAC[FORALL_PAIR_THM; finite_free_module] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                   `(G:B group,e:A->B->B)`; `f:B->B`]
      MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
    ASM_REWRITE_TAC[FST] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B->B` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[ring_unit; MODULE_DET] THEN
    EXISTS_TAC `module_det r (G:B group,e:A->B->B) (g:B->B)` THEN
    REWRITE_TAC[MODULE_DET] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `g:B->B`]
      MODULE_DET_COMPOSE) THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS `module_det r (G:B group,e:A->B->B) (\x:B. x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_DET_EQ THEN ASM_SIMP_TAC[FST; o_THM];
      REWRITE_TAC[MODULE_DET_ID]]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_basis]) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`]
    MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->B->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `a:B->B->A`]
    RING_DET_UNIT_INVERSE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':B->B->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                 `e:A->B->B`; `b:B->bool`;
                 `\y:B. group_sum G b (\z. (e:A->B->B) ((a':B->B->A) z y) z)`]
    MODULE_BASIS_HOMOMORPHISM_EXISTS) THEN
  ASM_REWRITE_TAC[GROUP_SUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!y. y IN b ==> (f:B->B)(g y) = y) /\ (!y. y IN b ==> (g:B->B)(f y) = y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `g:B->B`;
                     `b:B->bool`; `a:B->B->A`; `a':B->B->A`]
        MODULE_ENDOMORPHISM_MATRIX_COMPOSE);
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `g:B->B`; `f:B->B`;
                     `b:B->bool`; `a':B->B->A`; `a:B->B->A`]
        MODULE_ENDOMORPHISM_MATRIX_COMPOSE)] THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:B`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum G b
       (\w:B. (e:A->B->B) (if w = y then ring_1 r else ring_0 r) w)` THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `w:B` THEN DISCH_TAC THEN
       ASM_SIMP_TAC[];
       MATCH_MP_TAC MODULE_GROUP_SUM_DELTA THEN ASM_REWRITE_TAC[]]);
    ALL_TAC] THEN
  REWRITE_TAC[module_isomorphism; module_isomorphisms] THEN
  EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[FST] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                   `e:A->B->B`; `(g:B->B) o (f:B->B)`; `\x:B. x`; `b:B->bool`]
      MODULE_HOMOMORPHISMS_EQ_ON_SPAN);
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                   `e:A->B->B`; `(f:B->B) o (g:B->B)`; `\x:B. x`; `b:B->bool`]
      MODULE_HOMOMORPHISMS_EQ_ON_SPAN)] THEN
  ASM_REWRITE_TAC[o_THM; MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `(G:B group,e:A->B->B)` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Characteristic polynomial: that of the matrix, ring_charpoly r s a, the   *)
(* determinant of X - a over r[X]. For a basis given as an injective family  *)
(* it is the characteristic polynomial of the matrix on the index set        *)
(* (MODULE_CHARPOLY_INDEXED_BASIS). It is a monic polynomial, of degree the  *)
(* rank over a nontrivial ring (MODULE_CHARPOLY_DEG), and that of the        *)
(* identity is (X - 1)^n. Its constant coefficient is (-1)^n det f and its   *)
(* coefficient of degree n - 1 is minus the trace, and its value at c is the *)
(* determinant of c - f (MODULE_CHARPOLY_EVAL). It annihilates f             *)
(* (Cayley-Hamilton, from MODULE_CAYLEY_HAMILTON_RING_CHARPOLY), and it is   *)
(* preserved by an isomorphism M -> N carrying f to g, as the trace and the  *)
(* determinant are (MODULE_TRACE_DET_CHARPOLY_ISOMORPHISM, for the three at  *)
(* once).                                                                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_CHARPOLY_INDEXED_BASIS = prove
 (`!r (M:B group#(A->B->B)) f (h:K->B) k (m:K->K->A).
        module r M /\ module_homomorphism r (M,M) f /\
        FINITE k /\ module_basis r M (IMAGE h k) /\
        (!i j. i IN k /\ j IN k /\ h i = h j ==> i = j) /\
        (!i j. i IN k /\ j IN k ==> m i j IN ring_carrier r) /\
        (!j. j IN k
             ==> f(h j) = group_sum (FST M) k (\i. SND M (m i j) (h i)))
        ==> module_charpoly r M f = ring_charpoly r k m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULE_ENDOMORPHISM_MATRIX_REINDEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->B->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `f:B->B`;
                 `IMAGE (h:K->B) k`; `a:B->B->A`] MODULE_CHARPOLY_BASIS) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_CHARPOLY_REINDEX o
    lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_CHARPOLY_EQ THEN ASM_SIMP_TAC[]);;

let MODULE_CHARPOLY_UNDEFINED = prove
 (`!r (M:B group#(A->B->B)) f.
        ~(module r M /\ finite_free_module r M /\
          module_homomorphism r (M,M) f)
        ==> module_charpoly r M f = poly_1 r`,
  SIMP_TAC[module_charpoly]);;

let MODULE_CHARPOLY = prove
 (`!r (M:B group#(A->B->B)) f.
        module_charpoly r M f IN ring_carrier(poly_ring r (:1))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC
   `module r (M:B group#(A->B->B)) /\ finite_free_module r M /\
    module_homomorphism r (M,M) (f:B->B)`
  THENL
   [ALL_TAC;
    ASM_SIMP_TAC[MODULE_CHARPOLY_UNDEFINED] THEN
    REWRITE_TAC[poly_1; POLY_CONST; RING_1]] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [finite_free_module]) ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[RING_CHARPOLY]);;

let MODULE_CHARPOLY_EQ = prove
 (`!r (M:B group#(A->B->B)) f g.
        (!x. x IN group_carrier(FST M) ==> f x = g x)
        ==> module_charpoly r M f = module_charpoly r M g`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    REWRITE_TAC[module_charpoly; MATCH_MP MODULE_ENDOMORPHISM_MATRIX_EQ th]));;

let MODULE_CHARPOLY_ID = prove
 (`!r (M:B group#(A->B->B)) b.
        module r M /\ FINITE b /\ module_basis r M b
        ==> module_charpoly r M (\x. x) =
            poly_pow r (poly_sub r (poly_var r one) (poly_const r (ring_1 r)))
                     (CARD b)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `\x:B. x`; `b:B->bool`;
                 `\y z:B. if y = z then ring_1 r else ring_0 (r:A ring)`]
    MODULE_CHARPOLY_BASIS) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID; FST; SND] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_GROUP_SUM_DELTA] THEN MESON_TAC[RING_0; RING_1];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_CHARPOLY_ID]]);;

let MODULE_CHARPOLY_MONIC = prove
 (`!r (M:B group#(A->B->B)) f. monic r (module_charpoly r M f)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC
   `module r (M:B group#(A->B->B)) /\ finite_free_module r M /\
    module_homomorphism r (M,M) (f:B->B)`
  THENL
   [ALL_TAC; ASM_SIMP_TAC[MODULE_CHARPOLY_UNDEFINED; MONIC_POLY_1]] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [finite_free_module]) ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_CHARPOLY_MONIC]);;

let MODULE_CHARPOLY_DEG = prove
 (`!r (M:B group#(A->B->B)) f b.
        ~trivial_ring r /\
        module r M /\ module_homomorphism r (M,M) f /\
        FINITE b /\ module_basis r M b
        ==> poly_deg r (module_charpoly r M f) = CARD b`,
  REWRITE_TAC[TRIVIAL_RING_10] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_CHARPOLY_MONIC]);;

let MODULE_CHARPOLY_COEFF_0 = prove
 (`!r (M:B group#(A->B->B)) f b.
        module r M /\ module_homomorphism r (M,M) f /\
        FINITE b /\ module_basis r M b
        ==> coeff 0 (module_charpoly r M f) =
            ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (CARD b))
                       (module_det r M f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_CHARPOLY_COEFF_0]);;

let MODULE_CHARPOLY_COEFF_TRACE = prove
 (`!r (M:B group#(A->B->B)) f b.
        module r M /\ module_homomorphism r (M,M) f /\
        FINITE b /\ module_basis r M b /\ ~(b = {})
        ==> coeff (CARD b - 1) (module_charpoly r M f) =
            ring_neg r (module_trace r M f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_CHARPOLY_COEFF_TRACE]);;

let MODULE_CHARPOLY_EVAL = prove
 (`!r (M:B group#(A->B->B)) f c.
        module_homomorphism r (M,M) f /\ c IN ring_carrier r
        ==> poly_eval r (module_charpoly r M f) c =
            module_det r M (\x. group_div (FST M) (SND M c x) (f x))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `c:A`] THEN
  STRIP_TAC THEN
  MAP_EVERY ASM_CASES_TAC
   [`module r (G:B group,(e:A->B->B))`;
    `finite_free_module r (G:B group,(e:A->B->B))`] THEN
  ASM_SIMP_TAC[MODULE_CHARPOLY_UNDEFINED; MODULE_DET_UNDEFINED;
               POLY_EVAL_1] THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[finite_free_module; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `b:B->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `f:B->B`; `b:B->bool`]
    MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->B->A` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[RING_CHARPOLY_EVAL] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MODULE_DET_BASIS THEN ASM_REWRITE_TAC[FST; SND] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR; ETA_AX];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_0];
    ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  TRANS_TAC EQ_TRANS
   `group_sum G b
     (\z:B. group_mul G (if z = y then (e:A->B->B) c y else group_id G)
                        (group_inv G (e (a z y) z)))` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_MUL o
      rand o snd) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN ANTS_TAC THENL
     [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      CONJ_TAC THENL [COND_CASES_TAC; ALL_TAC] THEN
      MODULE_ASM_SIMP_TAC[GROUP_ID; GROUP_INV];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GROUP_SUM_DELTA; group_div] THEN
    ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABELIAN_GROUP_SUM_INV THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN MODULE_ASM_SIMP_TAC[];
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[] THEN MODULE_ASM_SIMP_TAC[RING_0; group_div]]);;

let MODULE_CHARPOLY_CAYLEY_HAMILTON = prove
 (`!r (M:B group#(A->B->B)) f b.
        module r M /\ module_homomorphism r (M,M) f /\
        FINITE b /\ module_basis r M b
        ==> !x. x IN group_carrier(FST M)
                ==> group_sum (FST M) (0..CARD b)
                     (\i. SND M (coeff i (module_charpoly r M f))
                                (ITER i f x)) =
                    group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `b:B->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_basis]) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`]
    MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_CAYLEY_HAMILTON_RING_CHARPOLY THEN ASM_REWRITE_TAC[]);;

let MODULE_TRACE_DET_CHARPOLY_ISOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g h.
        module r M /\
        module_homomorphism r (M,M) f /\ module_isomorphism r (M,N) h /\
        (!x. x IN group_carrier(FST M) ==> g(h x) = h(f x))
        ==> module_trace r N g = module_trace r M f /\
            module_det r N g = module_det r M f /\
            module_charpoly r N g = module_charpoly r M f`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->B`; `g:C->C`; `h:B->C`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `module r (H:C group,e':A->C->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_ISOMORPHIC_IMAGE; MODULE_ISOMORPHISM_IMP_ISOMORPHIC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `(H:C group,e':A->C->C)`;
                 `h:B->C`] MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `h':C->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `module_homomorphism r ((H:C group,e':A->C->C),(H,e')) g`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(h:B->C) o (f:B->B) o (h':C->B)` THEN
    ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
             EXISTS_TAC `(G:B group,e:A->B->B)` THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h':C->B) y IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM;
                      MODULE_HOMOMORPHISM_IN_CARRIER; FST];
        ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  ASM_CASES_TAC `finite_free_module r (G:B group,e:A->B->B)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [finite_free_module]);
    SUBGOAL_THEN `~finite_free_module r (H:C group,e':A->C->C)` ASSUME_TAC
    THENL
     [ASM_MESON_TAC[ISOMORPHIC_MODULE_FINITE_FREENESS; isomorphic_module];
      ASM_SIMP_TAC[MODULE_TRACE_UNDEFINED; MODULE_DET_UNDEFINED;
                   MODULE_CHARPOLY_UNDEFINED]]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`]
    MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `module_basis r (H:C group,e':A->C->C) (IMAGE (h:B->C) b) /\
    (!i j. i IN b /\ j IN b /\ h i = h j ==> i = j) /\
    (!j. j IN b
         ==> (g:C->C)(h j) = group_sum H b (\i. e' ((a:B->B->A) i j) (h i)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_BASIS_ISOMORPHIC_IMAGE THEN
      MAP_EVERY EXISTS_TAC [`G:B group`; `e:A->B->B`] THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[SUBSET];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
        `h:B->C`; `b:B->bool`; `\z. (a:B->B->A) z y`]
        MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE_INDEXED_BASIS;
    MATCH_MP_TAC MODULE_DET_INDEXED_BASIS;
    MATCH_MP_TAC MODULE_CHARPOLY_INDEXED_BASIS] THEN
  EXISTS_TAC `h:B->C` THEN ASM_REWRITE_TAC[FST; SND]);;

let MODULE_TRACE_ISOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g h.
        module r M /\
        module_homomorphism r (M,M) f /\ module_isomorphism r (M,N) h /\
        (!x. x IN group_carrier(FST M) ==> g(h x) = h(f x))
        ==> module_trace r N g = module_trace r M f`,
  MESON_TAC[MODULE_TRACE_DET_CHARPOLY_ISOMORPHISM]);;

let MODULE_DET_ISOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g h.
        module r M /\
        module_homomorphism r (M,M) f /\ module_isomorphism r (M,N) h /\
        (!x. x IN group_carrier(FST M) ==> g(h x) = h(f x))
        ==> module_det r N g = module_det r M f`,
  MESON_TAC[MODULE_TRACE_DET_CHARPOLY_ISOMORPHISM]);;

let MODULE_CHARPOLY_ISOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g h.
        module r M /\
        module_homomorphism r (M,M) f /\ module_isomorphism r (M,N) h /\
        (!x. x IN group_carrier(FST M) ==> g(h x) = h(f x))
        ==> module_charpoly r N g = module_charpoly r M f`,
  MESON_TAC[MODULE_TRACE_DET_CHARPOLY_ISOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* Endomorphisms of a free module free_module r s on a finite set, by their  *)
(* entries f(e_j) i: the trace, determinant and characteristic polynomial    *)
(* are those of the matrix of entries (MODULE_TRACE_FREE_MODULE,             *)
(* MODULE_DET_FREE_MODULE, MODULE_CHARPOLY_FREE_MODULE); the characteristic  *)
(* polynomial of the identity is (X - 1)^n (MODULE_CHARPOLY_FREE_MODULE_ID), *)
(* and if a ring homomorphism h takes the entries of f to those of f', it    *)
(* takes the trace, determinant and characteristic polynomial of f to those  *)
(* of f' (FREE_MODULE_TRACE_DET_CHARPOLY_HOMOMORPHIC_IMAGE).                 *)
(* ------------------------------------------------------------------------- *)

let MODULE_TRACE_DET_CHARPOLY_FREE_MODULE = prove
 (`!(r:A ring) (s:K->bool) (f:(K->A)->K->A).
        FINITE s /\
        module_homomorphism r (free_module r s,free_module r s) f
        ==> module_trace r (free_module r s) f =
            ring_sum r s (\i. f (free_module_basis r s i) i) /\
            module_det r (free_module r s) f =
            ring_det r s (\i j. f (free_module_basis r s j) i) /\
            module_charpoly r (free_module r s) f =
            ring_charpoly r s (\i j. f (free_module_basis r s j) i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `ring_1 r = ring_0 (r:A ring)` THENL
   [MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (s:K->bool)`;
                   `f:(K->A)->K->A`] MODULE_CHARPOLY) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:K->bool`;
                   `\i j. (f:(K->A)->K->A) (free_module_basis r s j) i`]
      RING_CHARPOLY) THEN
    MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (s:K->bool)`;
                   `f:(K->A)->K->A`] MODULE_DET) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:K->bool`;
                   `\i j. (f:(K->A)->K->A) (free_module_basis r s j) i`]
      RING_DET) THEN
    MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (s:K->bool)`;
                   `f:(K->A)->K->A`] MODULE_TRACE) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:K->bool`;
                   `\i. (f:(K->A)->K->A) (free_module_basis r s i) i`]
      RING_SUM) THEN
    SUBGOAL_THEN `ring_carrier r = {ring_0(r:A ring)}`
     (fun th -> SIMP_TAC[th; IN_SING]) THENL
     [ASM_REWRITE_TAC[GSYM trivial_ring; TRIVIAL_RING_10];
      REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN
      ASM_SMT_TAC[TRIVIAL_RING_POLY_0; TRIVIAL_RING_10]];
    ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) (s:K->bool)`; `f:(K->A)->K->A`;
    `free_module_basis (r:A ring) (s:K->bool)`; `s:K->bool`;
    `\i j. (f:(K->A)->K->A) (free_module_basis r s j) i`] th))
   [MODULE_CHARPOLY_INDEXED_BASIS; MODULE_DET_INDEXED_BASIS;
    MODULE_TRACE_INDEXED_BASIS] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT
   `a ==> (a ==> p) ==> (a ==> q) ==> (a ==> r) ==> p /\ q /\ r`) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; MODULE_BASIS_FREE_MODULE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[FREE_MODULE_BASIS_INJECTIVE; TRIVIAL_RING_10];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `s:K->bool` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    REWRITE_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE];
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FREE_MODULE_EXPANSION THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    REWRITE_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]]);;

let MODULE_TRACE_FREE_MODULE = prove
 (`!(r:A ring) (s:K->bool) (f:(K->A)->K->A).
        FINITE s /\
        module_homomorphism r (free_module r s,free_module r s) f
        ==> module_trace r (free_module r s) f =
            ring_sum r s (\i. f (free_module_basis r s i) i)`,
  SIMP_TAC[MODULE_TRACE_DET_CHARPOLY_FREE_MODULE]);;

let MODULE_DET_FREE_MODULE = prove
 (`!(r:A ring) (s:K->bool) (f:(K->A)->K->A).
        FINITE s /\
        module_homomorphism r (free_module r s,free_module r s) f
        ==> module_det r (free_module r s) f =
            ring_det r s (\i j. f (free_module_basis r s j) i)`,
  SIMP_TAC[MODULE_TRACE_DET_CHARPOLY_FREE_MODULE]);;

let MODULE_CHARPOLY_FREE_MODULE = prove
 (`!(r:A ring) (s:K->bool) (f:(K->A)->K->A).
        FINITE s /\
        module_homomorphism r (free_module r s,free_module r s) f
        ==> module_charpoly r (free_module r s) f =
            ring_charpoly r s (\i j. f (free_module_basis r s j) i)`,
  SIMP_TAC[MODULE_TRACE_DET_CHARPOLY_FREE_MODULE]);;

let MODULE_CHARPOLY_FREE_MODULE_ID = prove
 (`!(r:A ring) (s:K->bool) f.
        FINITE s /\
        (!x. x IN group_carrier(FST(free_module r s)) ==> f x = x)
        ==> module_charpoly r (free_module r s) f =
            poly_pow r (poly_sub r (poly_var r one) (poly_const r (ring_1 r)))
              (CARD s)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `module_charpoly r (free_module r s) (\x:K->A. x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_CHARPOLY_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_CHARPOLY_FREE_MODULE; MODULE_HOMOMORPHISM_ID] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP RING_CHARPOLY_ID th)]) THEN
  MATCH_MP_TAC RING_CHARPOLY_EQ THEN
  SIMP_TAC[free_module_basis; RESTRICTION]);;

let FREE_MODULE_TRACE_DET_CHARPOLY_HOMOMORPHIC_IMAGE = prove
 (`!(r:A ring) (s:B ring) h (k:K->bool) f f'.
        ring_homomorphism(r,s) h /\ FINITE k /\
        module_homomorphism r (free_module r k,free_module r k) f /\
        module_homomorphism s (free_module s k,free_module s k) f' /\
        (!i j. i IN k /\ j IN k
               ==> f' (free_module_basis s k j) i =
                   h(f (free_module_basis r k j) i))
        ==> module_trace s (free_module s k) f' =
            h(module_trace r (free_module r k) f) /\
            module_det s (free_module s k) f' =
            h(module_det r (free_module r k) f) /\
            module_charpoly s (free_module s k) f' =
            h o module_charpoly r (free_module r k) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i j. i IN k /\ j IN k
          ==> (f:(K->A)->K->A) (free_module_basis r k j) i IN ring_carrier r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `k:K->bool` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> can (find_term ((=) `f:(K->A)->K->A`)) (concl th))) THEN
    REWRITE_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_TRACE_FREE_MODULE; MODULE_DET_FREE_MODULE;
               MODULE_CHARPOLY_FREE_MODULE] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_SUM th) o rand o snd)) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[o_THM];
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `k:K->bool`;
                   `\i j. (f:(K->A)->K->A) (free_module_basis r k j) i`]
      RING_DET_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_DET_EQ THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `k:K->bool`;
                   `\i j. (f:(K->A)->K->A) (free_module_basis r k j) i`]
      RING_CHARPOLY_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_CHARPOLY_EQ THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The product with a matrix A is an endomorphism of the module              *)
(* ring_vector_module r of column vectors, with A as its matrix on the       *)
(* standard basis; so its trace, determinant and characteristic polynomial   *)
(* are ring_matrix_trace r A, ring_matrix_det r A and                        *)
(* ring_matrix_charpoly r A of Algebra/matrix_groups.ml.                     *)
(* ------------------------------------------------------------------------- *)

let MODULE_TRACE_DET_CHARPOLY_RING_MATRIX_VECTOR_MUL = prove
 (`!r (A:A^N^N).
        ring_matrix r A
        ==> module_trace r (ring_vector_module r)
                         (ring_matrix_vector_mul r A) =
            ring_matrix_trace r A /\
            module_det r (ring_vector_module r)
                       (ring_matrix_vector_mul r A) =
            ring_matrix_det r A /\
            module_charpoly r (ring_vector_module r)
                            (ring_matrix_vector_mul r A) =
            ring_matrix_charpoly r A`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ring_matrix_trace; ring_matrix_det; ring_matrix_charpoly] THEN
  ASM_CASES_TAC `trivial_ring (r:A ring)` THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `ring_vector_module r:(A^N)group#(A->A^N->A^N)`;
      `ring_matrix_vector_mul r (A:A^N^N)`] MODULE_CHARPOLY) THEN
    MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`; `\i j. (A:A^N^N)$i$j`]
      RING_CHARPOLY) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `ring_vector_module r:(A^N)group#(A->A^N->A^N)`;
      `ring_matrix_vector_mul r (A:A^N^N)`] MODULE_DET) THEN
    MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`; `\i j. (A:A^N^N)$i$j`]
      RING_DET) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `ring_vector_module r:(A^N)group#(A->A^N->A^N)`;
      `ring_matrix_vector_mul r (A:A^N^N)`] MODULE_TRACE) THEN
    MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`; `\i. (A:A^N^N)$i$i`]
      RING_SUM) THEN
    REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN
    FIRST_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [trivial_ring]) THEN
    REWRITE_TAC[IN_SING] THEN ASM_MESON_TAC[TRIVIAL_RING_POLY_0];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL)
  THEN
  SUBGOAL_THEN
   `(!i j. i IN 1..dimindex(:N) /\ j IN 1..dimindex(:N) /\
           ring_vector_basis r i:A^N = ring_vector_basis r j
           ==> i = j) /\
    (!i j. i IN 1..dimindex(:N) /\ j IN 1..dimindex(:N)
           ==> (A:A^N^N)$i$j IN ring_carrier r) /\
    (!j. j IN 1..dimindex(:N)
         ==> ring_matrix_vector_mul r (A:A^N^N) (ring_vector_basis r j) =
             group_sum (FST(ring_vector_module r)) (1..dimindex(:N))
              (\i. SND(ring_vector_module r) (A$i$j)
                     (ring_vector_basis r i)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_NUMSEG; RING_VECTOR_MODULE] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[RING_VECTOR_BASIS_EQ];
      ASM_MESON_TAC[ring_matrix];
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS_COLUMN] THEN
      MP_TAC(ISPECL [`r:A ring`; `(lambda i. (A:A^N^N)$i$j):A^N`]
        RING_VECTOR_BASIS_EXPANSION) THEN
      ANTS_TAC THENL
       [SIMP_TAC[ring_vector; LAMBDA_BETA] THEN ASM_MESON_TAC[ring_matrix];
        DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th])] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[IN_NUMSEG; LAMBDA_BETA]];
    ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL
   [`r:A ring`; `ring_vector_module r:(A^N)group#(A->A^N->A^N)`;
    `ring_matrix_vector_mul r (A:A^N^N)`;
    `ring_vector_basis r:num->A^N`; `1..dimindex(:N)`;
    `\i j. (A:A^N^N)$i$j`] th))
   [MODULE_TRACE_INDEXED_BASIS; MODULE_DET_INDEXED_BASIS;
    MODULE_CHARPOLY_INDEXED_BASIS] THEN
  ASM_REWRITE_TAC[MODULE_RING_VECTOR_MODULE; FINITE_NUMSEG;
                  MODULE_BASIS_RING_VECTOR_BASIS; ETA_AX] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Algebras. If an algebra s over r through h is free of finite rank as a    *)
(* module, the trace and determinant of the multiplication by b on           *)
(* algebra_module (r,s) h are algebra_trace (r,s) h b and                    *)
(* algebra_norm (r,s) h b of Library/ring_det.ml, and for a basis v 0, ...,  *)
(* v (d - 1) its characteristic polynomial is that of                        *)
(* mul_matrix (r,s) h d v b, by the lemmas for a basis given as an injective *)
(* family (MODULE_TRACE_DET_CHARPOLY_MUL_MATRIX has the three values in such *)
(* a basis). The module must be free: algebra_trace and                      *)
(* algebra_norm are defined through any finite projective basis, where       *)
(* module_trace and module_det have their default values unless the module   *)
(* is free.                                                                  *)
(* ------------------------------------------------------------------------- *)

let MODULE_TRACE_DET_CHARPOLY_MUL_MATRIX = prove
 (`!(r:A ring) (s:B ring) (h:A->B) (d:num) (v:num->B) b.
        ring_homomorphism(r,s) h /\
        (!i j. i < d /\ j < d /\ v i = v j ==> i = j) /\
        module_basis r (algebra_module (r,s) h) (IMAGE v {i | i < d}) /\
        b IN ring_carrier s
        ==> module_trace r (algebra_module (r,s) h) (ring_mul s b) =
            ring_sum r {i | i < d} (\i. mul_matrix (r,s) h d v b i i) /\
            module_det r (algebra_module (r,s) h) (ring_mul s b) =
            ring_det r {i | i < d} (mul_matrix (r,s) h d v b) /\
            module_charpoly r (algebra_module (r,s) h) (ring_mul s b) =
            ring_charpoly r {i | i < d} (mul_matrix (r,s) h d v b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `free_basis (r,s) (h:A->B) d (v:num->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_BASIS_IMP_FREE_BASIS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r,s) (h:A->B)`; `ring_mul s (b:B)`;
    `v:num->B`; `{i:num | i < d}`; `mul_matrix (r,s) (h:A->B) d v b`] th))
   [MODULE_CHARPOLY_INDEXED_BASIS; MODULE_DET_INDEXED_BASIS;
    MODULE_TRACE_INDEXED_BASIS] THEN
  MATCH_MP_TAC(TAUT
   `a ==> (a ==> p) ==> (a ==> q) ==> (a ==> r) ==> p /\ q /\ r`) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_HOMOMORPHISM_ALGEBRA_MODULE_MUL;
               FINITE_NUMSEG_LT; IN_ELIM_THM; MUL_MATRIX_IN_CARRIER] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[algebra_module; FST; SND; GROUP_SUM_RING_ADDITIVE_GROUP;
               FINITE_NUMSEG_LT; MUL_MATRIX_EXPAND]);;

let MODULE_TRACE_DET_ALGEBRA_TRACE_NORM = prove
 (`!(r:A ring) (s:B ring) (h:A->B) b.
        ring_homomorphism(r,s) h /\
        finite_free_module r (algebra_module (r,s) h) /\
        b IN ring_carrier s
        ==> module_trace r (algebra_module (r,s) h) (ring_mul s b) =
            algebra_trace (r,s) h b /\
            module_det r (algebra_module (r,s) h) (ring_mul s b) =
            algebra_norm (r,s) h b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_free_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`c:B->bool`; `CARD(c:B->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  ABBREV_TAC `d = CARD(c:B->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i j. i < d /\ j < d /\ (v:num->B) i = v j ==> i = j`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `c = IMAGE (v:num->B) {i | i < d}` SUBST_ALL_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:num`; `v:num->B`;
                 `b:B`] MODULE_TRACE_DET_CHARPOLY_MUL_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(BINOP_CONV SYM_CONV) THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALGEBRA_TRACE_FREE_BASIS;
    MATCH_MP_TAC ALGEBRA_NORM_FREE_BASIS] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_BASIS_IMP_FREE_BASIS THEN
  ASM_REWRITE_TAC[]);;

let MODULE_TRACE_ALGEBRA_TRACE = prove
 (`!(r:A ring) (s:B ring) (h:A->B) b.
        ring_homomorphism(r,s) h /\
        finite_free_module r (algebra_module (r,s) h) /\
        b IN ring_carrier s
        ==> module_trace r (algebra_module (r,s) h) (ring_mul s b) =
            algebra_trace (r,s) h b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULE_TRACE_DET_ALGEBRA_TRACE_NORM) THEN ASM_SIMP_TAC[]);;

let MODULE_DET_ALGEBRA_NORM = prove
 (`!(r:A ring) (s:B ring) (h:A->B) b.
        ring_homomorphism(r,s) h /\
        finite_free_module r (algebra_module (r,s) h) /\
        b IN ring_carrier s
        ==> module_det r (algebra_module (r,s) h) (ring_mul s b) =
            algebra_norm (r,s) h b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULE_TRACE_DET_ALGEBRA_TRACE_NORM) THEN ASM_SIMP_TAC[]);;

let MODULE_CHARPOLY_MUL_MATRIX = prove
 (`!(r:A ring) (s:B ring) (h:A->B) (d:num) (v:num->B) b.
        ring_homomorphism(r,s) h /\
        (!i j. i < d /\ j < d /\ v i = v j ==> i = j) /\
        module_basis r (algebra_module (r,s) h) (IMAGE v {i | i < d}) /\
        b IN ring_carrier s
        ==> module_charpoly r (algebra_module (r,s) h) (ring_mul s b) =
            ring_charpoly r {i | i < d} (mul_matrix (r,s) h d v b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULE_TRACE_DET_CHARPOLY_MUL_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Functional pairings of finite free algebras. For an algebra t over l with *)
(* a finite basis s and an l-linear functional lam, the pairing              *)
(* (x,y) |-> lam(x y) has the Gram determinant ring_det l s of the matrix    *)
(* lam(i j), the basis indexing itself; the trace form, whose Gram           *)
(* determinant is the discriminant, is the main instance; lam(x i) for x     *)
(* with coordinates c is the i-th row of the Gram matrix applied to c        *)
(* (ALGEBRA_FUNCTIONAL_PAIRING_GRAM). If the Gram determinant is a unit the  *)
(* pairing is perfect, over any ring l: only 0 pairs to 0 with every y, and  *)
(* every functional is y |-> lam(x y) for some x                             *)
(* (ALGEBRA_FUNCTIONAL_PAIRING_PERFECT). And the Gram determinant lies       *)
(* outside a maximal ideal m of l if every x outside m t has some y with     *)
(* lam(x y) outside m (ALGEBRA_FUNCTIONAL_PAIRING_DET_NOT_IN_MAXIMAL, where  *)
(* x is given by its coordinates in the basis, one of them outside m).       *)
(* ------------------------------------------------------------------------- *)

(* lam(x i) for x with coordinates c: the Gram matrix applied to c.          *)
let ALGEBRA_FUNCTIONAL_PAIRING_GRAM = prove
 (`!(l:L ring) (t:T ring) ht s lam.
        ring_homomorphism(l,t) ht /\ FINITE s /\
        module_basis l (algebra_module (l,t) ht) s /\
        module_homomorphism l (algebra_module (l,t) ht,ring_module l) lam
        ==> !i c. i IN ring_carrier t /\
                  (!j. j IN s ==> c j IN ring_carrier l)
                  ==> lam(ring_mul t
                           (ring_sum t s (\j. ring_mul t (ht(c j)) j)) i) =
                      ring_sum l s
                       (\j. ring_mul l (lam(ring_mul t i j)) (c j))`,
  REWRITE_TAC[algebra_module; ring_module] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
   (REWRITE_RULE[algebra_module] MODULE_ALGEBRA_MODULE)) THEN
  ASSUME_TAC(REWRITE_RULE[ring_module]
   (ISPEC `l:L ring` MODULE_RING_MODULE)) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[RING_ADDITIVE_GROUP; SUBSET] o
    MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[RING_ADDITIVE_GROUP] o CONJUNCT1 o
    MATCH_MP MODULE_HOMOMORPHISM_GROUP_FACTS) THEN
  MP_TAC(ISPECL
   [`l:L ring`; `ring_additive_group(t:T ring)`;
    `\a x. ring_mul t ((ht:L->T) a) x`; `ring_additive_group(l:L ring)`;
    `ring_mul (l:L ring)`; `(lam:T->L) o ring_mul t i`; `s:T->bool`;
    `c:T->L`] MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP; SUBSET;
               o_THM] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
     `ring_additive_group(t:T ring),(\a x. ring_mul t ((ht:L->T) a) x)` THEN
    ASM_SIMP_TAC[REWRITE_RULE[algebra_module]
      MODULE_HOMOMORPHISM_ALGEBRA_MODULE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul t (ring_sum t s (\j. ring_mul t ((ht:L->T)(c j)) j)) i =
    ring_mul t i (ring_sum t s (\j. ring_mul t (ht(c j)) j))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_SIMP_TAC[RING_MUL]);;

let ALGEBRA_FUNCTIONAL_PAIRING_PERFECT = prove
 (`!(l:L ring) (t:T ring) ht s lam.
        ring_homomorphism(l,t) ht /\ FINITE s /\
        module_basis l (algebra_module (l,t) ht) s /\
        module_homomorphism l (algebra_module (l,t) ht,ring_module l) lam /\
        ring_unit l (ring_det l s (\i j. lam(ring_mul t i j)))
        ==> (!x. x IN ring_carrier t /\
                 (!y. y IN ring_carrier t ==> lam(ring_mul t x y) = ring_0 l)
                 ==> x = ring_0 t) /\
            (!g. module_homomorphism l
                   (algebra_module (l,t) ht,ring_module l) g
                 ==> ?x. x IN ring_carrier t /\
                         !y. y IN ring_carrier t
                             ==> lam(ring_mul t x y) = g y)`,
  REWRITE_TAC[algebra_module; ring_module] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
   (REWRITE_RULE[algebra_module] MODULE_ALGEBRA_MODULE)) THEN
  ASSUME_TAC(REWRITE_RULE[ring_module]
   (ISPEC `l:L ring` MODULE_RING_MODULE)) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[RING_ADDITIVE_GROUP; SUBSET] o
    MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[RING_ADDITIVE_GROUP] o CONJUNCT1 o
    MATCH_MP MODULE_HOMOMORPHISM_GROUP_FACTS) THEN
  SUBGOAL_THEN
   `!i j. i IN s /\ j IN s ==> (lam:T->L)(ring_mul t i j) IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`; `s:T->bool`; `lam:T->L`]
    ALGEBRA_FUNCTIONAL_PAIRING_GRAM) THEN
  ASM_REWRITE_TAC[algebra_module; ring_module] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:T` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:L ring`;
      `ring_additive_group(t:T ring),(\a x. ring_mul t ((ht:L->T) a) x)`;
      `s:T->bool`; `x:T`] MODULE_BASIS_COORDINATES) THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:T->L`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `k:T` THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(c:T->L) k = ring_0 l` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_RCANCEL THEN MAP_EVERY EXISTS_TAC
       [`l:L ring`; `ring_det l s (\i j. (lam:T->L)(ring_mul t i j))`] THEN
      ASM_SIMP_TAC[RING_0; RING_UNIT_IMP_REGULAR; RING_MUL_LZERO;
                   RING_UNIT_IN_CARRIER] THEN
      MATCH_MP_TAC RING_DET_DEPENDENT_COLUMNS_MUL THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `i:T` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`i:T`; `c:T->L`]) THEN
      ASM_SIMP_TAC[];
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO]];
    X_GEN_TAC `g:T->L` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[RING_ADDITIVE_GROUP] o CONJUNCT1 o
      MATCH_MP MODULE_HOMOMORPHISM_GROUP_FACTS) THEN
    MP_TAC(ISPECL
     [`l:L ring`; `s:T->bool`; `\i j. (lam:T->L)(ring_mul t i j)`; `g:T->L`]
     RING_MATRIX_SOLVE) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:T->L` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_sum t s (\j. ring_mul t ((ht:L->T)(c j)) j)` THEN
    REWRITE_TAC[RING_SUM] THEN
    MP_TAC(ISPECL
     [`l:L ring`; `ring_additive_group(t:T ring)`;
      `\a x. ring_mul t ((ht:L->T) a) x`; `ring_additive_group(l:L ring)`;
      `ring_mul (l:L ring)`;
      `(lam:T->L) o
       ring_mul t (ring_sum t s (\j. ring_mul t ((ht:L->T)(c j)) j))`;
      `g:T->L`; `s:T->bool`] MODULE_HOMOMORPHISMS_EQ_ON_SPAN) THEN
    FIRST_X_ASSUM(SUBST1_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_BASIS_PAIR]) THEN
    ASM_SIMP_TAC[o_THM; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
     `ring_additive_group(t:T ring),(\a x. ring_mul t ((ht:L->T) a) x)` THEN
    ASM_SIMP_TAC[RING_SUM; REWRITE_RULE[algebra_module]
      MODULE_HOMOMORPHISM_ALGEBRA_MODULE_MUL]]);;

let ALGEBRA_FUNCTIONAL_PAIRING_DET_NOT_IN_MAXIMAL = prove
 (`!(l:L ring) (t:T ring) ht s lam m.
        maximal_ideal l m /\ ring_homomorphism(l,t) ht /\ FINITE s /\
        module_basis l (algebra_module (l,t) ht) s /\
        module_homomorphism l (algebra_module (l,t) ht,ring_module l) lam /\
        (!c. (!b. b IN s ==> c b IN ring_carrier l) /\
             (?b. b IN s /\ ~(c b IN m))
             ==> ?y. y IN ring_carrier t /\
                     ~(lam(ring_mul t
                             (ring_sum t s (\b. ring_mul t (ht(c b)) b)) y)
                       IN m))
        ==> ~(ring_det l s (\i j. lam(ring_mul t i j)) IN m)`,
  REWRITE_TAC[algebra_module; ring_module] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
   (REWRITE_RULE[algebra_module] MODULE_ALGEBRA_MODULE)) THEN
  ASSUME_TAC(REWRITE_RULE[ring_module]
   (ISPEC `l:L ring` MODULE_RING_MODULE)) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[RING_ADDITIVE_GROUP; SUBSET] o
    MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[RING_ADDITIVE_GROUP] o CONJUNCT1 o
    MATCH_MP MODULE_HOMOMORPHISM_GROUP_FACTS) THEN
  SUBGOAL_THEN
   `!i j. i IN s /\ j IN s ==> (lam:T->L)(ring_mul t i j) IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`; `s:T->bool`; `lam:T->L`]
    ALGEBRA_FUNCTIONAL_PAIRING_GRAM) THEN
  ASM_REWRITE_TAC[algebra_module; ring_module] THEN DISCH_TAC THEN
  DISCH_TAC THEN
  (* Over the field l/m the columns of the Gram matrix are dependent *)
  SUBGOAL_THEN
   `?a. (!j. j IN s ==> a j IN ring_carrier l) /\
        (?j. j IN s /\ ~(a j IN m)) /\
        (!i. i IN s
             ==> ring_sum l s
                  (\j. ring_mul l ((lam:T->L)(ring_mul t i j)) (a j)) IN m)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      RING_HOMOMORPHISM_IN_CARRIER)) THEN
    MP_TAC(ISPECL
     [`quotient_ring l (m:L->bool)`; `s:T->bool`;
      `\i j. ring_coset l (m:L->bool) ((lam:T->L)(ring_mul t i j))`]
     RING_DET_EQ_0_COLUMNS) THEN
    MP_TAC(ISPECL
     [`l:L ring`; `quotient_ring l (m:L->bool)`; `ring_coset l (m:L->bool)`;
      `s:T->bool`; `\i j. (lam:T->L)(ring_mul t i j)`]
     RING_DET_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_DET] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:T->L->bool`
     (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:T->L` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `j:T` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~((c:T->L->bool) j = m)` THEN
      ASM_SIMP_TAC[RING_COSET_EQ_IDEAL];
      ALL_TAC] THEN
    X_GEN_TAC `i:T` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:L ring`; `m:L->bool`;
      `ring_sum l s (\j. ring_mul l ((lam:T->L)(ring_mul t i j)) (a j))`]
     RING_COSET_EQ_IDEAL) THEN
    ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
     [SYM(MATCH_MP th (ASSUME `(i:T) IN s`))]) THEN
    FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
      (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:T` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[o_THM; MATCH_MP RING_HOMOMORPHISM_MUL th]);
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:T->L`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `j:T` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
  X_GEN_TAC `y:T` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul t (ring_sum t s (\b. ring_mul t ((ht:L->T)(a b)) b)) y =
    ring_mul t y (ring_sum t s (\b. ring_mul t (ht(a b)) b))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`;
    `ring_additive_group(t:T ring),(\a x. ring_mul t ((ht:L->T) a) x)`;
    `s:T->bool`; `y:T`] MODULE_BASIS_COORDINATES) THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:T->L`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_SIMP_TAC[RING_SUM] THEN MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:T` THEN DISCH_TAC THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Canonical forms of an endomorphism h of a finitely generated module M     *)
(* over a field f, through the module over f[X] that h defines, in which a   *)
(* polynomial p acts as p(h). With the structure and uniqueness theorems for *)
(* finitely generated modules over a principal ideal domain                  *)
(* (Algebra/pidmodules.ml) this gives the rational canonical form with its   *)
(* invariant factors, the similarity invariants, the minimal polynomial, the *)
(* Jordan form when the minimal polynomial splits, and the criterion for a   *)
(* basis of eigenvectors. Bases of the cyclic summands in which X acts by a  *)
(* companion matrix or by a Jordan block then give the forms for matrices up *)
(* to similarity: existence, and uniqueness both for two matrices with given *)
(* decompositions of their modules over f[X] and for the Jordan and block    *)
(* companion matrices themselves. The module over r[X]                       *)
(* (endomorphism_poly_module, defined with Cayley-Hamilton in the first      *)
(* part), the minimal polynomial and the Jordan and companion bases are      *)
(* defined over any ring r.                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Homomorphisms between the r[X]-modules of endomorphisms h of M and k of N *)
(* are the r-linear maps f with f o h = k o f on M. In particular the two    *)
(* modules are isomorphic iff some isomorphism of M onto N carries h to k:   *)
(* for N = M, iff h and k are similar.                                       *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_ENDOMORPHISM_POLY_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) h k f.
        module r M /\ module r N /\
        module_homomorphism r (M,M) h /\ module_homomorphism r (N,N) k
        ==> (module_homomorphism (poly_ring r (:1))
              (endomorphism_poly_module r M h,
               endomorphism_poly_module r N k) f <=>
             module_homomorphism r (M,N) f /\
             !x. x IN group_carrier(FST M) ==> f(h x) = k(f x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_homomorphism; FST_ENDOMORPHISM_POLY_MODULE] THEN
  ASM_CASES_TAC
   `group_homomorphism (FST(M:B group#(A->B->B)),FST(N:C group#(A->C->C)))
                       (f:B->C)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`poly_const r a:(1->num)->A`; `x:B`]);
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`poly_var r one:(1->num)->A`; `x:B`])] THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV; ENDOMORPHISM_POLY_MODULE_CONST;
                 ENDOMORPHISM_POLY_MODULE_VAR];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `k:C->C`]
    MODULE_ENDOMORPHISM_POLY_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `h:B->B`]
    MODULE_ENDOMORPHISM_POLY_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(REWRITE_RULE[FST_ENDOMORPHISM_POLY_MODULE]
     (MATCH_MP MODULE_SMUL_GEN th))) THEN
  DISCH_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN
  REWRITE_TAC[FORALL_ONE_THM; IN_UNIV] THEN
  MODULE_ASM_SIMP_TAC[ENDOMORPHISM_POLY_MODULE_CONST;
                      ENDOMORPHISM_POLY_MODULE_VAR;
                      FST_ENDOMORPHISM_POLY_MODULE]);;

let MODULE_ISOMORPHISM_ENDOMORPHISM_POLY_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) h k f.
        module r M /\ module r N /\
        module_homomorphism r (M,M) h /\ module_homomorphism r (N,N) k
        ==> (module_isomorphism (poly_ring r (:1))
              (endomorphism_poly_module r M h,
               endomorphism_poly_module r N k) f <=>
             module_isomorphism r (M,N) f /\
             !x. x IN group_carrier(FST M) ==> f(h x) = k(f x))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_ENDOMORPHISM_POLY_MODULE) THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM;
               MODULE_ENDOMORPHISM_POLY_MODULE] THEN
  REWRITE_TAC[ENDOMORPHISM_POLY_MODULE] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[CONJ_ACI]);;

let ISOMORPHIC_ENDOMORPHISM_POLY_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) h k.
        module r M /\ module r N /\
        module_homomorphism r (M,M) h /\ module_homomorphism r (N,N) k
        ==> (isomorphic_module (poly_ring r (:1))
              (endomorphism_poly_module r M h,
               endomorphism_poly_module r N k) <=>
             ?f. module_isomorphism r (M,N) f /\
                 !x. x IN group_carrier(FST M) ==> f(h x) = k(f x))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP MODULE_ISOMORPHISM_ENDOMORPHISM_POLY_MODULE) THEN
  REWRITE_TAC[ENDOMORPHISM_POLY_MODULE; isomorphic_module] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* If M is finitely generated over r, the r[X]-module of h is finitely       *)
(* generated (by the same elements), and the characteristic polynomial of    *)
(* any matrix expressing h on a finite set of generators kills it            *)
(* (ENDOMORPHISM_POLY_MODULE_RING_CHARPOLY, in the first part); if M is free *)
(* of finite rank, module_charpoly r M h kills it. So the r[X]-module of an  *)
(* endomorphism of a finitely generated module is a torsion module: a        *)
(* characteristic polynomial is monic, hence a regular element of r[X].      *)
(* ------------------------------------------------------------------------- *)

let FINITELY_GENERATED_ENDOMORPHISM_POLY_MODULE = prove
 (`!r (M:B group#(A->B->B)) h.
        module r M /\ module_homomorphism r (M,M) h /\
        finitely_generated_module r M
        ==> finitely_generated_module (poly_ring r (:1))
              (endomorphism_poly_module r M h)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finitely_generated_module; FST_ENDOMORPHISM_POLY_MODULE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:B->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MESON_TAC[MODULE_SPAN_SUBSET_GEN; FST_ENDOMORPHISM_POLY_MODULE];
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th])] THEN
  TRANS_TAC SUBSET_TRANS
   `module_span r
     (restrict_scalars (poly_const r)
       (endomorphism_poly_module r (M:B group#(A->B->B)) h)) b` THEN
  SIMP_TAC[MODULE_SPAN_RESTRICT_SCALARS_SUBSET;
           RING_HOMOMORPHISM_POLY_CONST] THEN
  MATCH_MP_TAC(SET_RULE `(s:C->bool) = t ==> s SUBSET t`) THEN
  MATCH_MP_TAC MODULE_SPAN_EQ THEN
  ASM_SIMP_TAC[RESTRICT_SCALARS; FST_ENDOMORPHISM_POLY_MODULE;
               ENDOMORPHISM_POLY_MODULE_CONST]);;

let ENDOMORPHISM_POLY_MODULE_MODULE_CHARPOLY = prove
 (`!r (M:B group#(A->B->B)) f x.
        module r M /\ finite_free_module r M /\
        module_homomorphism r (M,M) f /\ x IN group_carrier(FST M)
        ==> SND(endomorphism_poly_module r M f) (module_charpoly r M f) x =
            group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; finite_free_module; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`; `x:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_basis]) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`]
    MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ENDOMORPHISM_POLY_MODULE_RING_CHARPOLY THEN ASM_REWRITE_TAC[]);;

let MODULE_TORSION_ENDOMORPHISM_POLY_MODULE = prove
 (`!r (M:B group#(A->B->B)) h.
        module r M /\ module_homomorphism r (M,M) h /\
        finitely_generated_module r M
        ==> module_torsion (poly_ring r (:1))
              (endomorphism_poly_module r M h) =
            group_carrier(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`] THEN
  REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`; `b:B->bool`]
    MODULE_ENDOMORPHISM_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->B->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`;
                 `b:B->bool`; `a:B->B->A`]
    ENDOMORPHISM_POLY_MODULE_RING_CHARPOLY) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ENDOMORPHISM_POLY_MODULE; module_torsion] THEN DISCH_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; FST] THEN X_GEN_TAC `x:B` THEN
  EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `ring_charpoly r b (a:B->B->A)` THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[ring_regular; ring_zerodivisor; RING_CHARPOLY;
              NOT_EXISTS_THM] THEN
  X_GEN_TAC `q:(1->num)->A` THEN
  REWRITE_TAC[CONJUNCT2 POLY_RING_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `q:(1->num)->A`] POLY_TOP_NONZERO) THEN
  ASM_REWRITE_TAC[CONJUNCT2 POLY_RING_CLAUSES] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_charpoly r b (a:B->B->A)`;
                 `q:(1->num)->A`] POLY_MUL_LEADING_COEFF) THEN
  MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `a:B->B->A`]
    RING_CHARPOLY_MONIC) THEN
  ASM_REWRITE_TAC[monic; RING_POLYNOMIAL; RING_CHARPOLY; COEFF_POLY_0] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[RING_MUL_LID; COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL]);;

(* ------------------------------------------------------------------------- *)
(* The rational canonical form, in module form: the f[X]-module of an        *)
(* endomorphism of a finitely generated module over a field f (a             *)
(* finite-dimensional vector space) is a direct sum of cyclic modules        *)
(* f[X]/(d_i), where d_1 | ... | d_s are monic and nonconstant (the          *)
(* invariant factors). There is no free part, because the module is torsion  *)
(* (Cayley-Hamilton).                                                        *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_CANONICAL_FORM = prove
 (`!f (M:B group#(A->B->B)) h.
        field f /\ module f M /\ finitely_generated_module f M /\
        module_homomorphism f (M,M) h
        ==> ?s d. (!i. 1 <= i /\ i <= s
                       ==> d i IN ring_carrier(poly_ring f (:1)) /\
                           monic f (d i) /\ 1 <= poly_deg f (d i)) /\
                  (!i. 1 <= i /\ i < s
                       ==> ring_divides (poly_ring f (:1)) (d i) (d(i + 1))) /\
                  isomorphic_module (poly_ring f (:1))
                   (endomorphism_poly_module f M h,
                    sum_module (1..s)
                     (\i. quotient_module (ring_module (poly_ring f (:1)))
                           (ideal_generated (poly_ring f (:1)) {d i})))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_POLY_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MAP_EVERY (MP_TAC o ISPECL [`f:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`])
   [MODULE_TORSION_ENDOMORPHISM_POLY_MODULE;
    FINITELY_GENERATED_ENDOMORPHISM_POLY_MODULE;
    MODULE_ENDOMORPHISM_POLY_MODULE] THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
  REWRITE_TAC[ENDOMORPHISM_POLY_MODULE] THEN
  ABBREV_TAC
   `act = poly_extend (f,module_bicommutant f (G,e) h)
           (\a. RESTRICTION (group_carrier G) ((e:A->B->B) a))
           (\v:1. RESTRICTION (group_carrier G) (h:B->B))` THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `G:B group`;
                 `act:((1->num)->A)->B->B`]
    PID_MODULE_STRUCTURE_THEOREM_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `s:num`
   (X_CHOOSE_THEN `d:num->(1->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[TAUT
       `a /\ b /\ c /\ d /\ i ==> g <=>
        i ==> a /\ b /\ c /\ d ==> g`]
      MODULE_TORSION_ISOMORPHIC_PROD_FREE_MODULE))))))) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING; FINITE_NUMSEG;
               MODULE_SUM_MODULE; MODULE_QUOTIENT_RING_MODULE;
               RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN(LABEL_TAC "iso" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `?d':num->(1->num)->A.
      !i. 1 <= i /\ i <= s
          ==> d' i IN ring_carrier(poly_ring f (:1)) /\ monic f (d' i) /\
              ring_associates (poly_ring f (:1)) (d i) (d' i)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC MONIC_ASSOCIATE_EXISTS THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `d':num->(1->num)->A`)] THEN
  MAP_EVERY EXISTS_TAC [`s:num`; `d':num->(1->num)->A`] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
    W(MP_TAC o PART_MATCH (rand o rand) MONIC_UNIT_EQ_DEG_0 o rand o snd) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[RING_ASSOCIATES_UNIT];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_MESON_TAC[RING_ASSOCIATES_DIVIDES; ARITH_RULE
     `1 <= i /\ i < s ==> i <= s /\ 1 <= i + 1 /\ i + 1 <= s`];
    REMOVE_THEN "iso" (MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] ISOMORPHIC_MODULE_TRANS)) THEN
    MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_BIJECTIONS THEN
    MAP_EVERY EXISTS_TAC [`I:num->num`; `I:num->num`] THEN
    REWRITE_TAC[I_THM] THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    MATCH_MP_TAC(MESON[ISOMORPHIC_MODULE_REFL]
     `x = y
      ==> isomorphic_module r ((M:C->B group#(A->B->B)) x,M y)`) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) IDEALS_GENERATED_SING_EQ o snd) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[RING_ASSOCIATES_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the rational canonical form: sums of cyclic modules         *)
(* f[X]/(d_i) for monic nonconstant chains d_1 | ... | d_s are isomorphic    *)
(* iff the chains are equal. So the monic invariant factors of an            *)
(* endomorphism are well defined, and two endomorphisms are similar iff they *)
(* have the same invariant factors (the similarity invariants).              *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHIC_SUM_QUOTIENT_MONIC_CHAINS = prove
 (`!f s (d:num->(1->num)->A) s' d'.
        field f /\
        (!i. 1 <= i /\ i <= s
             ==> d i IN ring_carrier(poly_ring f (:1)) /\
                 monic f (d i) /\ 1 <= poly_deg f (d i)) /\
        (!i. 1 <= i /\ i < s
             ==> ring_divides (poly_ring f (:1)) (d i) (d(i + 1))) /\
        (!i. 1 <= i /\ i <= s'
             ==> d' i IN ring_carrier(poly_ring f (:1)) /\
                 monic f (d' i) /\ 1 <= poly_deg f (d' i)) /\
        (!i. 1 <= i /\ i < s'
             ==> ring_divides (poly_ring f (:1)) (d' i) (d'(i + 1)))
        ==> (isomorphic_module (poly_ring f (:1))
              (sum_module (1..s)
                (\i. quotient_module (ring_module (poly_ring f (:1)))
                      (ideal_generated (poly_ring f (:1)) {d i})),
               sum_module (1..s')
                (\i. quotient_module (ring_module (poly_ring f (:1)))
                      (ideal_generated (poly_ring f (:1)) {d' i}))) <=>
             s = s' /\ !i. 1 <= i /\ i <= s ==> d i = d' i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `!p:(1->num)->A.
        p IN ring_carrier(poly_ring f (:1)) /\ monic f p /\
        1 <= poly_deg f p
        ==> ~(p = ring_0(poly_ring f (:1))) /\
            ~ring_unit (poly_ring f (:1)) p`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[MONIC_UNIT_EQ_DEG_0] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN MATCH_MP_TAC MONIC_IMP_NONZERO THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
    ASM_MESON_TAC[IN_POLY_RING_CARRIER];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `0`; `s:num`;
                   `d:num->(1->num)->A`; `0`; `s':num`;
                   `d':num->(1->num)->A`] PID_INVARIANT_FACTORS_UNIQUE) THEN
    ASM_SIMP_TAC[PID_POLY_RING] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULES THEN
      ASM_REWRITE_TAC[ISOMORPHIC_MODULE_REFL];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC MONIC_ASSOCIATES_EQ THEN EXISTS_TAC `f:A ring` THEN
    ASM_SIMP_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_BIJECTIONS THEN
    MAP_EVERY EXISTS_TAC [`I:num->num`; `I:num->num`] THEN
    ASM_SIMP_TAC[I_THM; IN_NUMSEG; ISOMORPHIC_MODULE_REFL]]);;

let RATIONAL_CANONICAL_FORM_UNIQUE = prove
 (`!f (M:B group#(A->B->B)) h s (d:num->(1->num)->A) s' d'.
        field f /\
        (!i. 1 <= i /\ i <= s
             ==> d i IN ring_carrier(poly_ring f (:1)) /\
                 monic f (d i) /\ 1 <= poly_deg f (d i)) /\
        (!i. 1 <= i /\ i < s
             ==> ring_divides (poly_ring f (:1)) (d i) (d(i + 1))) /\
        (!i. 1 <= i /\ i <= s'
             ==> d' i IN ring_carrier(poly_ring f (:1)) /\
                 monic f (d' i) /\ 1 <= poly_deg f (d' i)) /\
        (!i. 1 <= i /\ i < s'
             ==> ring_divides (poly_ring f (:1)) (d' i) (d'(i + 1))) /\
        isomorphic_module (poly_ring f (:1))
         (endomorphism_poly_module f M h,
          sum_module (1..s)
           (\i. quotient_module (ring_module (poly_ring f (:1)))
                 (ideal_generated (poly_ring f (:1)) {d i}))) /\
        isomorphic_module (poly_ring f (:1))
         (endomorphism_poly_module f M h,
          sum_module (1..s')
           (\i. quotient_module (ring_module (poly_ring f (:1)))
                 (ideal_generated (poly_ring f (:1)) {d' i})))
        ==> s = s' /\ !i. 1 <= i /\ i <= s ==> d i = d' i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `s:num`; `d:num->(1->num)->A`; `s':num`;
                 `d':num->(1->num)->A`]
    ISOMORPHIC_SUM_QUOTIENT_MONIC_CHAINS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `endomorphism_poly_module f (M:B group#(A->B->B)) h` THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
  ASM_REWRITE_TAC[]);;

let SIMILAR_ENDOMORPHISMS_INVARIANT_FACTORS = prove
 (`!f (M:B group#(A->B->B)) (N:C group#(A->C->C)) h k
    s (d:num->(1->num)->A) s' d'.
        field f /\ module f M /\ module f N /\
        module_homomorphism f (M,M) h /\ module_homomorphism f (N,N) k /\
        (!i. 1 <= i /\ i <= s
             ==> d i IN ring_carrier(poly_ring f (:1)) /\
                 monic f (d i) /\ 1 <= poly_deg f (d i)) /\
        (!i. 1 <= i /\ i < s
             ==> ring_divides (poly_ring f (:1)) (d i) (d(i + 1))) /\
        (!i. 1 <= i /\ i <= s'
             ==> d' i IN ring_carrier(poly_ring f (:1)) /\
                 monic f (d' i) /\ 1 <= poly_deg f (d' i)) /\
        (!i. 1 <= i /\ i < s'
             ==> ring_divides (poly_ring f (:1)) (d' i) (d'(i + 1))) /\
        isomorphic_module (poly_ring f (:1))
         (endomorphism_poly_module f M h,
          sum_module (1..s)
           (\i. quotient_module (ring_module (poly_ring f (:1)))
                 (ideal_generated (poly_ring f (:1)) {d i}))) /\
        isomorphic_module (poly_ring f (:1))
         (endomorphism_poly_module f N k,
          sum_module (1..s')
           (\i. quotient_module (ring_module (poly_ring f (:1)))
                 (ideal_generated (poly_ring f (:1)) {d' i})))
        ==> ((?g. module_isomorphism f (M,N) g /\
                  !x. x IN group_carrier(FST M) ==> g(h x) = k(g x)) <=>
             s = s' /\ !i. 1 <= i /\ i <= s ==> d i = d' i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `h:B->B`; `k:C->C`] ISOMORPHIC_ENDOMORPHISM_POLY_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`f:A ring`; `s:num`; `d:num->(1->num)->A`; `s':num`;
                 `d':num->(1->num)->A`]
    ISOMORPHIC_SUM_QUOTIENT_MONIC_CHAINS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_CONG THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The rational canonical form for matrices. A square matrix A over r gives  *)
(* the endomorphism v |-> A v of the vector module r^N. Two matrices are     *)
(* similar, A = P B P^-1 with P in GL_N(r), iff these endomorphisms are      *)
(* similar (RING_MATRIX_SIMILAR_INTERTWINE in Algebra/matrix_modules.ml). So *)
(* over a field every square matrix has a rational canonical form, and A and *)
(* B are similar iff they have the same invariant factors.                   *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_RATIONAL_CANONICAL_FORM = prove
 (`!f (A:A^N^N).
        field f /\ ring_matrix f A
        ==> ?s d. (!i. 1 <= i /\ i <= s
                       ==> d i IN ring_carrier(poly_ring f (:1)) /\
                           monic f (d i) /\ 1 <= poly_deg f (d i)) /\
                  (!i. 1 <= i /\ i < s
                       ==> ring_divides (poly_ring f (:1)) (d i) (d(i + 1))) /\
                  isomorphic_module (poly_ring f (:1))
                   (endomorphism_poly_module f (ring_vector_module f)
                      (ring_matrix_vector_mul f A),
                    sum_module (1..s)
                     (\i. quotient_module (ring_module (poly_ring f (:1)))
                           (ideal_generated (poly_ring f (:1)) {d i})))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RATIONAL_CANONICAL_FORM THEN
  ASM_SIMP_TAC[MODULE_RING_VECTOR_MODULE;
               FINITELY_GENERATED_RING_VECTOR_MODULE;
               MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL]);;

let RING_MATRIX_SIMILAR_INVARIANT_FACTORS = prove
 (`!f (A:A^N^N) B s (d:num->(1->num)->A) s' d'.
        field f /\ ring_matrix f A /\ ring_matrix f B /\
        (!i. 1 <= i /\ i <= s
             ==> d i IN ring_carrier(poly_ring f (:1)) /\
                 monic f (d i) /\ 1 <= poly_deg f (d i)) /\
        (!i. 1 <= i /\ i < s
             ==> ring_divides (poly_ring f (:1)) (d i) (d(i + 1))) /\
        (!i. 1 <= i /\ i <= s'
             ==> d' i IN ring_carrier(poly_ring f (:1)) /\
                 monic f (d' i) /\ 1 <= poly_deg f (d' i)) /\
        (!i. 1 <= i /\ i < s'
             ==> ring_divides (poly_ring f (:1)) (d' i) (d'(i + 1))) /\
        isomorphic_module (poly_ring f (:1))
         (endomorphism_poly_module f (ring_vector_module f)
            (ring_matrix_vector_mul f A),
          sum_module (1..s)
           (\i. quotient_module (ring_module (poly_ring f (:1)))
                 (ideal_generated (poly_ring f (:1)) {d i}))) /\
        isomorphic_module (poly_ring f (:1))
         (endomorphism_poly_module f (ring_vector_module f)
            (ring_matrix_vector_mul f B),
          sum_module (1..s')
           (\i. quotient_module (ring_module (poly_ring f (:1)))
                 (ideal_generated (poly_ring f (:1)) {d' i})))
        ==> ((?P. P IN group_carrier(general_linear_group f) /\
                  A = ring_matrix_mul f (ring_matrix_mul f P B)
                                        (ring_matrix_inv f P)) <=>
             s = s' /\ !i. 1 <= i /\ i <= s ==> d i = d' i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_SIMILAR_INTERTWINE] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ring_vector_module f:(A^N)group#(A->A^N->A^N)`;
    `ring_vector_module f:(A^N)group#(A->A^N->A^N)`;
    `ring_matrix_vector_mul f (A:A^N^N)`;
    `ring_matrix_vector_mul f (B:A^N^N)`;
    `s:num`; `d:num->(1->num)->A`; `s':num`; `d':num->(1->num)->A`]
   SIMILAR_ENDOMORPHISMS_INVARIANT_FACTORS) THEN
  ASM_SIMP_TAC[MODULE_RING_VECTOR_MODULE;
               MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `group_carrier(FST(ring_vector_module f:(A^N)group#(A->A^N->A^N))) =
    {v | ring_vector f v}`
   (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
  REWRITE_TAC[ring_vector_module; RING_VECTOR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The minimal polynomial of an endomorphism h of a module: the monic        *)
(* generator of the annihilator of the r[X]-module of h, and poly_0 r if     *)
(* there is none. Over a field it always generates the annihilator           *)
(* (MODULE_MINIMAL_POLYNOMIAL_ANNIHILATOR), and it is poly_0 exactly when    *)
(* only the zero polynomial kills the module; for a finitely generated       *)
(* module it is monic (MODULE_MINIMAL_POLYNOMIAL), as the module is torsion. *)
(* A polynomial kills the module iff the minimal polynomial divides it.      *)
(* ------------------------------------------------------------------------- *)

let module_minimal_polynomial = new_definition
 `module_minimal_polynomial (r:A ring) (M:B group#(A->B->B))
                                  (h:B->B) =
        if ?p. p IN ring_carrier(poly_ring r (:1)) /\ monic r p /\
               module_annihilator (poly_ring r (:1))
                 (endomorphism_poly_module r M h) =
               ideal_generated (poly_ring r (:1)) {p}
        then @p. p IN ring_carrier(poly_ring r (:1)) /\ monic r p /\
                 module_annihilator (poly_ring r (:1))
                   (endomorphism_poly_module r M h) =
                 ideal_generated (poly_ring r (:1)) {p}
        else poly_0 r`;;

let MODULE_MINIMAL_POLYNOMIAL_IN_CARRIER = prove
 (`!r (M:B group#(A->B->B)) h.
        module_minimal_polynomial r M h IN
        ring_carrier(poly_ring r (:1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_minimal_polynomial] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN SIMP_TAC[];
    MP_TAC(ISPEC `poly_ring (r:A ring) (:1)` RING_0) THEN
    REWRITE_TAC[POLY_RING_CLAUSES]]);;

let MODULE_MINIMAL_POLYNOMIAL_ANNIHILATOR = prove
 (`!f (M:B group#(A->B->B)) h.
        field f /\ module f M /\ module_homomorphism f (M,M) h
        ==> module_minimal_polynomial f M h IN
            ring_carrier(poly_ring f (:1)) /\
            (monic f (module_minimal_polynomial f M h) \/
             module_minimal_polynomial f M h = poly_0 f) /\
            module_annihilator (poly_ring f (:1))
              (endomorphism_poly_module f M h) =
            ideal_generated (poly_ring f (:1))
              {module_minimal_polynomial f M h}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[MODULE_MINIMAL_POLYNOMIAL_IN_CARRIER] THEN
  REWRITE_TAC[module_minimal_polynomial] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN CONV_TAC TAUT; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_POLY_RING) THEN
  MP_TAC(ISPECL [`f:A ring`; `M:B group#(A->B->B)`; `h:B->B`]
    MODULE_ENDOMORPHISM_POLY_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_MODULE_ANNIHILATOR) THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `module_annihilator (poly_ring f (:1))
     (endomorphism_poly_module f (M:B group#(A->B->B)) h)` o CONJUNCT2 o
   GEN_REWRITE_RULE I [PID]) THEN
  ASM_REWRITE_TAC[principal_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(1->num)->A` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `q:(1->num)->A = ring_0(poly_ring f (:1))` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[POLY_RING_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `q:(1->num)->A`] MONIC_ASSOCIATE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:(1->num)->A` o
    GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  ASM_MESON_TAC[IDEALS_GENERATED_SING_EQ; RING_ASSOCIATES_SYM]);;

let MODULE_MINIMAL_POLYNOMIAL = prove
 (`!f (M:B group#(A->B->B)) h.
        field f /\ module f M /\ finitely_generated_module f M /\
        module_homomorphism f (M,M) h
        ==> module_minimal_polynomial f M h IN
            ring_carrier(poly_ring f (:1)) /\
            monic f (module_minimal_polynomial f M h) /\
            module_annihilator (poly_ring f (:1))
              (endomorphism_poly_module f M h) =
            ideal_generated (poly_ring f (:1))
              {module_minimal_polynomial f M h}`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`]
    MODULE_MINIMAL_POLYNOMIAL_ANNIHILATOR) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT
   `(d /\ z ==> F) ==> c /\ (m \/ z) /\ d ==> c /\ m /\ d`) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN `poly_0 f = ring_0(poly_ring (f:A ring) (:1))` SUBST1_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES]; REWRITE_TAC[IDEAL_GENERATED_0]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_POLY_RING) THEN
  MAP_EVERY (MP_TAC o ISPECL [`f:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`])
   [MODULE_TORSION_ENDOMORPHISM_POLY_MODULE;
    FINITELY_GENERATED_ENDOMORPHISM_POLY_MODULE;
    MODULE_ENDOMORPHISM_POLY_MODULE] THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
  REWRITE_TAC[ENDOMORPHISM_POLY_MODULE] THEN
  ABBREV_TAC
   `act = poly_extend (f,module_bicommutant f (G,e) h)
           (\a. RESTRICTION (group_carrier G) ((e:A->B->B) a))
           (\v:1. RESTRICTION (group_carrier G) (h:B->B))` THEN
  REPLICATE_TAC 3 DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `G:B group`;
                 `act:((1->num)->A)->B->B`]
    FINITELY_GENERATED_MODULE_TORSION_ANNIHILATOR) THEN
  ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(1->num)->A` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[module_annihilator; EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `c:(1->num)->A`) THEN
  ASM_REWRITE_TAC[IN_SING; IN_ELIM_THM]);;

let MODULE_MINIMAL_POLYNOMIAL_DIVIDES = prove
 (`!f (M:B group#(A->B->B)) h p.
        field f /\ module f M /\ module_homomorphism f (M,M) h /\
        p IN ring_carrier(poly_ring f (:1))
        ==> (ring_divides (poly_ring f (:1))
               (module_minimal_polynomial f M h) p <=>
             !x. x IN group_carrier(FST M)
                 ==> SND(endomorphism_poly_module f M h) p x =
                     group_id(FST M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_REWRITE_TAC I [EQ_SYM_EQ] THEN
  MP_TAC(ISPECL [`f:A ring`; `M:B group#(A->B->B)`; `h:B->B`]
    MODULE_MINIMAL_POLYNOMIAL_ANNIHILATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)) THEN
  ASM_SIMP_TAC[GSYM IN_IDEAL_GENERATED_SING_EQ] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[module_annihilator; IN_ELIM_THM;
                  FST_ENDOMORPHISM_POLY_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* Over a field, a monic generator of the annihilator is the minimal         *)
(* polynomial (MODULE_MINIMAL_POLYNOMIAL_UNIQUE). So the minimal polynomial  *)
(* is the last invariant factor d_s (or 1 if s = 0, when M is trivial). It   *)
(* divides the characteristic polynomial of any matrix of h on a finite set  *)
(* of generators, and module_charpoly r M h if M is free of finite rank.     *)
(* ------------------------------------------------------------------------- *)

let MODULE_MINIMAL_POLYNOMIAL_UNIQUE = prove
 (`!f (M:B group#(A->B->B)) h p.
        field f /\ module f M /\ module_homomorphism f (M,M) h /\
        p IN ring_carrier(poly_ring f (:1)) /\ monic f p /\
        module_annihilator (poly_ring f (:1))
          (endomorphism_poly_module f M h) =
        ideal_generated (poly_ring f (:1)) {p}
        ==> module_minimal_polynomial f M h = p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `M:B group#(A->B->B)`; `h:B->B`]
    MODULE_MINIMAL_POLYNOMIAL_ANNIHILATOR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `m = module_minimal_polynomial f (M:B group#(A->B->B)) h` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC MONIC_ASSOCIATES_EQ THEN EXISTS_TAC `f:A ring` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    W(MP_TAC o PART_MATCH (rand o rand) IDEALS_GENERATED_SING_EQ o snd) THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(p:(1->num)->A) IN ideal_generated (poly_ring f (:1)) {m}`
    MP_TAC THENL
     [ASM_MESON_TAC[IN_IDEAL_GENERATED_SELF]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN
    MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `p:(1->num)->A`]
      RING_DIVIDES_ZERO) THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN ASM_MESON_TAC[]]);;

let MODULE_MINIMAL_POLYNOMIAL_INVARIANT_FACTOR = prove
 (`!f (M:B group#(A->B->B)) h s (d:num->(1->num)->A).
        field f /\ module f M /\ module_homomorphism f (M,M) h /\
        (!i. 1 <= i /\ i <= s
             ==> d i IN ring_carrier(poly_ring f (:1)) /\
                 monic f (d i) /\ 1 <= poly_deg f (d i)) /\
        (!i. 1 <= i /\ i < s
             ==> ring_divides (poly_ring f (:1)) (d i) (d(i + 1))) /\
        isomorphic_module (poly_ring f (:1))
         (endomorphism_poly_module f M h,
          sum_module (1..s)
           (\i. quotient_module (ring_module (poly_ring f (:1)))
                 (ideal_generated (poly_ring f (:1)) {d i})))
        ==> module_minimal_polynomial f M h =
            if s = 0 then poly_1 f else d s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_MINIMAL_POLYNOMIAL_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(if s = 0 then poly_1 f else (d:num->(1->num)->A) s) IN
    ring_carrier(poly_ring f (:1)) /\
    monic f (if s = 0 then poly_1 f else d s)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `s = 0` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[MONIC_POLY_1] THEN REWRITE_TAC[poly_1; POLY_CONST; RING_1];
      ASM_SIMP_TAC[LE_REFL; LE_1]];
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP ISOMORPHIC_MODULE_ANNIHILATOR) THEN
  GEN_REWRITE_TAC LAND_CONV [MODULE_ANNIHILATOR_SUM_MODULE] THEN
  SIMP_TAC[MODULE_ANNIHILATOR_QUOTIENT_RING; RING_IDEAL_IDEAL_GENERATED] THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_NUMSEG] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `a:(1->num)->A` THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `~(1 <= i /\ i <= 0)`] THENL
   [SUBGOAL_THEN `poly_1 f:(1->num)->A = ring_1(poly_ring f (:1))`
    SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
    REWRITE_TAC[RING_DIVIDES_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `d:num->(1->num)->A`;
                 `s:num`] RING_DIVIDES_CHAIN) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `s:num`)) THEN
    ASM_SIMP_TAC[LE_REFL; ARITH_RULE `~(s = 0) ==> 1 <= s`];
    DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ring_divides]; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_DIVIDES_TRANS THEN
    EXISTS_TAC `(d:num->(1->num)->A) s` THEN ASM_SIMP_TAC[LE_REFL]]);;

let MODULE_MINIMAL_POLYNOMIAL_DIVIDES_RING_CHARPOLY = prove
 (`!f G (e:A->B->B) h b (a:B->B->A).
        field f /\ module f (G,e) /\ module_homomorphism f ((G,e),(G,e)) h /\
        FINITE b /\ b SUBSET group_carrier G /\
        module_span f (G,e) b = group_carrier G /\
        (!y z. y IN b /\ z IN b ==> a y z IN ring_carrier f) /\
        (!y. y IN b ==> h y = group_sum G b (\z. e (a z y) z))
        ==> ring_divides (poly_ring f (:1))
             (module_minimal_polynomial f (G,e) h)
             (ring_charpoly f b a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`;
                 `ring_charpoly f b (a:B->B->A)`]
    MODULE_MINIMAL_POLYNOMIAL_DIVIDES) THEN
  ASM_REWRITE_TAC[RING_CHARPOLY] THEN DISCH_THEN SUBST1_TAC THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ENDOMORPHISM_POLY_MODULE_RING_CHARPOLY THEN ASM_REWRITE_TAC[]);;

let MODULE_MINIMAL_POLYNOMIAL_DIVIDES_MODULE_CHARPOLY = prove
 (`!r (M:B group#(A->B->B)) f.
        field r /\ module r M /\ finite_free_module r M /\
        module_homomorphism r (M,M) f
        ==> ring_divides (poly_ring r (:1))
             (module_minimal_polynomial r M f) (module_charpoly r M f)`,
  REWRITE_TAC[FORALL_PAIR_THM; finite_free_module] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)
     ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_basis]) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `f:B->B`; `b:B->bool`]
    MODULE_TRACE_DET_CHARPOLY_MATRIX_EXISTS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_MINIMAL_POLYNOMIAL_DIVIDES_RING_CHARPOLY THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For an algebra l over k through h and an element x of l, a polynomial p   *)
(* acts on algebra_module (k,l) h through the multiplication by x as the     *)
(* multiplication by p(x). So for a field extension the minimal polynomial   *)
(* of that endomorphism is minimal_polynomial (k,l) h x of                   *)
(* Library/fieldtheory.ml (both are poly_0 k for a transcendental x).        *)
(* ------------------------------------------------------------------------- *)

let ENDOMORPHISM_POLY_MODULE_ALGEBRA_MODULE_MUL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) x p y.
        ring_homomorphism(k,l) h /\ x IN ring_carrier l /\
        p IN ring_carrier(poly_ring k (:1)) /\ y IN ring_carrier l
        ==> SND(endomorphism_poly_module k (algebra_module (k,l) h)
                 (ring_mul l x)) p y =
            ring_mul l (poly_extend (k,l) h (\v. x) p) y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `algebra_module (k:A ring,l:B ring) h`;
    `ring_mul (l:B ring) x`; `p:(1->num)->A`;
    `poly_deg k (p:(1->num)->A)`; `y:B`]
   ENDOMORPHISM_POLY_MODULE_ACTION) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_HOMOMORPHISM_ALGEBRA_MODULE_MUL;
               LE_REFL; algebra_module; FST; SND; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; FINITE_NUMSEG] THEN
  SUBGOAL_THEN
   `!i. ITER i (ring_mul l x) y = ring_mul l (ring_pow l (x:B) i) y`
   (fun th -> REWRITE_TAC[th])
  THENL
   [INDUCT_TAC THEN
    ASM_SIMP_TAC[ITER; ring_pow; RING_MUL_LID; RING_MUL_ASSOC; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. (h:A->B) (coeff i (p:(1->num)->A)) IN ring_carrier l`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `coeff i (p:(1->num)->A)`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `\v:1. (x:B)`;
                 `p:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM RING_SUM_RMUL; FINITE_NUMSEG; RING_MUL; RING_POW] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW]);;

let MODULE_MINIMAL_POLYNOMIAL_ALGEBRA_MODULE_MUL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) x.
        field_extension (k,l) h /\ x IN ring_carrier l
        ==> module_minimal_polynomial k (algebra_module (k,l) h)
              (ring_mul l x) =
            minimal_polynomial (k,l) h x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring k (:1))
        ==> (p IN module_annihilator (poly_ring k (:1))
                   (endomorphism_poly_module k (algebra_module (k,l) h)
                     (ring_mul l x)) <=>
             poly_extend (k,l) (h:A->B) (\v. x) p = ring_0 l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(1->num)->A` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[module_annihilator; IN_ELIM_THM;
                    FST_ENDOMORPHISM_POLY_MODULE] THEN
    SUBGOAL_THEN
     `FST(algebra_module (k:A ring,l:B ring) h) = ring_additive_group l`
     (fun th -> REWRITE_TAC[th; RING_ADDITIVE_GROUP])
    THENL [REWRITE_TAC[FST_ALGEBRA_MODULE]; ALL_TAC] THEN
    ASM_SIMP_TAC[ENDOMORPHISM_POLY_MODULE_ALGEBRA_MODULE_MUL] THEN
    EQ_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `ring_1 (l:B ring)`) THEN
      SIMP_TAC[RING_1; RING_MUL_RID; POLY_EXTEND];
      DISCH_THEN SUBST1_TAC THEN SIMP_TAC[RING_MUL_LZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] MODULE_ALGEBRA_MODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    MODULE_HOMOMORPHISM_ALGEBRA_MODULE_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `M = algebra_module (k:A ring,l:B ring) h` THEN
  REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `algebraic_over (k,l) (h:A->B) x` THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
      MINIMAL_POLYNOMIAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULE_MINIMAL_POLYNOMIAL_UNIQUE THEN
    ASM_REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `p:(1->num)->A` THEN
    ASM_CASES_TAC `p IN ring_carrier(poly_ring (k:A ring) (:1))` THENL
     [ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; MINIMAL_POLYNOMIAL_DIVIDES];
      MATCH_MP_TAC(TAUT `~p /\ ~q ==> (p <=> q)`) THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[module_annihilator; IN_ELIM_THM];
        ASM_MESON_TAC[IDEAL_GENERATED_SUBSET; SUBSET]]];
    ASM_REWRITE_TAC[minimal_polynomial] THEN
    MP_TAC(ISPECL [`k:A ring`; `M:B group#(A->B->B)`; `ring_mul (l:B ring) x`]
      MODULE_MINIMAL_POLYNOMIAL_ANNIHILATOR) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `m = module_minimal_polynomial k (M:B group#(A->B->B))
            (ring_mul l x)` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:(1->num)->A`) THEN
    ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN DISCH_TAC THEN
    UNDISCH_TAC `~algebraic_over (k,l) (h:A->B) x` THEN
    ASM_REWRITE_TAC[algebraic_over] THEN
    EXISTS_TAC `m:(1->num)->A` THEN ASM_REWRITE_TAC[POLY_RING_CLAUSES] THEN
    MATCH_MP_TAC MONIC_IMP_NONZERO THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; RING_POLYNOMIAL]]);;

(* ------------------------------------------------------------------------- *)
(* Cayley-Hamilton for matrices. The characteristic polynomial of v |-> A v  *)
(* on the free module r^N is that of A, and it kills the r[X]-module of that *)
(* endomorphism (ENDOMORPHISM_POLY_MODULE_MODULE_CHARPOLY). So the           *)
(* characteristic polynomial of A kills every vector in the r[X]-module of   *)
(* v |-> A v; equivalently the sum of the matrices coeff i * A^i, written    *)
(* entry by entry, is the zero matrix.                                       *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_CAYLEY_HAMILTON_VECTOR = prove
 (`!r (A:A^N^N) v.
        ring_matrix r A /\ ring_vector r v
        ==> SND(endomorphism_poly_module r (ring_vector_module r)
                  (ring_matrix_vector_mul r A))
              (ring_matrix_charpoly r A) v =
            ring_vector_0 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_vector_module r:(A^N)group#(A->A^N->A^N)`;
    `ring_matrix_vector_mul r (A:A^N^N)`; `v:A^N`]
   ENDOMORPHISM_POLY_MODULE_MODULE_CHARPOLY) THEN
  ASM_SIMP_TAC[MODULE_RING_VECTOR_MODULE;
               FINITE_FREE_MODULE_RING_VECTOR_MODULE;
               MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL;
               MODULE_TRACE_DET_CHARPOLY_RING_MATRIX_VECTOR_MUL] THEN
  ASM_REWRITE_TAC[ring_vector_module; RING_VECTOR_GROUP; IN_ELIM_THM]);;

let RING_MATRIX_CAYLEY_HAMILTON = prove
 (`!r (A:A^N^N).
        ring_matrix r A
        ==> (lambda j k.
              ring_sum r (0..dimindex(:N))
               (\i. ring_mul r (coeff i (ring_matrix_charpoly r A))
                                ((ring_matrix_pow r A i)$j$k)))
            :A^N^N =
            ring_matrix_0 r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_matrix_0; ring_matrix_charpoly] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  ABBREV_TAC
   `c = ring_charpoly r (1..dimindex(:N)) (\i j. (A:A^N^N)$i$j)` THEN
  MP_TAC(ISPECL [`r:A ring`; `A:A^N^N`; `ring_vector_basis r k:A^N`]
    RING_MATRIX_CAYLEY_HAMILTON_VECTOR) THEN
  ASM_REWRITE_TAC[RING_VECTOR_BASIS; ring_matrix_charpoly] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_vector_module r:(A^N)group#(A->A^N->A^N)`;
                 `ring_matrix_vector_mul r (A:A^N^N)`; `c:(1->num)->A`;
                 `dimindex(:N)`; `ring_vector_basis r k:A^N`]
    ENDOMORPHISM_POLY_MODULE_ACTION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_RING_VECTOR_MODULE;
                 MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL] THEN
    EXPAND_TAC "c" THEN REWRITE_TAC[RING_CHARPOLY] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`; `\i j. (A:A^N^N)$i$j`]
        RING_CHARPOLY_DEG_COEFF) THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; CARD_NUMSEG_1] THEN
      ANTS_TAC THENL [ASM_SMT_TAC[ring_matrix]; SIMP_TAC[]];
      REWRITE_TAC[ring_vector_module; RING_VECTOR_GROUP; IN_ELIM_THM;
                  RING_VECTOR_BASIS]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ring_vector_module; ring_vector_cmul; ring_vector_0] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\v:A^N. v$j`) THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_VECTOR_GROUP_SUM_COMPONENT o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; ring_vector; LAMBDA_BETA] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN X_GEN_TAC `m:num` THEN
    STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [EXPAND_TAC "c" THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
      MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`; `\i j. (A:A^N^N)$i$j`]
        RING_CHARPOLY) THEN
      SIMP_TAC[IN_POLY_RING_CARRIER];
      MP_TAC(ISPECL [`r:A ring`; `A:A^N^N`; `n:num`;
                     `ring_vector_basis r k:A^N`]
        RING_MATRIX_VECTOR_MUL_POW) THEN
      ASM_REWRITE_TAC[RING_VECTOR_BASIS] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`r:A ring`; `ring_matrix_pow r (A:A^N^N) n`;
                     `ring_vector_basis r k:A^N`]
        RING_MATRIX_VECTOR_MUL) THEN
      ASM_SIMP_TAC[ring_vector]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `A:A^N^N`; `i:num`;
                 `ring_vector_basis r k:A^N`] RING_MATRIX_VECTOR_MUL_POW) THEN
  ASM_REWRITE_TAC[RING_VECTOR_BASIS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS; RING_MATRIX_POW]);;

(* ------------------------------------------------------------------------- *)
(* The Jordan form, in module form. If the minimal polynomial splits into    *)
(* linear factors, every elementary divisor, which divides it                *)
(* (MODULE_MINIMAL_POLYNOMIAL_SUM_QUOTIENT), is a power of some X - c, so    *)
(* the f[X]-module of h is a direct sum of cyclic modules of the form        *)
(* jordan_module f c k = f[X]/((X - c)^k). Conversely the product of the     *)
(* (X - c)^k kills such a sum, so that the minimal polynomial divides it and *)
(* splits as well (JORDAN_FORM). The decomposition exists over an            *)
(* algebraically closed field; for a matrix it exists iff the characteristic *)
(* polynomial splits (RING_MATRIX_JORDAN_FORM, below with the Jordan         *)
(* matrix).                                                                  *)
(* ------------------------------------------------------------------------- *)

let MODULE_MINIMAL_POLYNOMIAL_SUM_QUOTIENT = prove
 (`!f (M:B group#(A->B->B)) h m (q:num->(1->num)->A).
        field f /\ module f M /\ module_homomorphism f (M,M) h /\
        (!j. 1 <= j /\ j <= m ==> q j IN ring_carrier(poly_ring f (:1))) /\
        isomorphic_module (poly_ring f (:1))
         (endomorphism_poly_module f M h,
          sum_module (1..m)
           (\j. quotient_module (ring_module (poly_ring f (:1)))
                 (ideal_generated (poly_ring f (:1)) {q j})))
        ==> !j. 1 <= j /\ j <= m
                ==> ring_divides (poly_ring f (:1)) (q j)
                     (module_minimal_polynomial f M h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `M:B group#(A->B->B)`; `h:B->B`]
    MODULE_MINIMAL_POLYNOMIAL_ANNIHILATOR) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP ISOMORPHIC_MODULE_ANNIHILATOR) THEN
  REWRITE_TAC[MODULE_ANNIHILATOR_SUM_MODULE] THEN
  SIMP_TAC[MODULE_ANNIHILATOR_QUOTIENT_RING; RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC
   `module_minimal_polynomial f (M:B group#(A->B->B)) h`) THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SELF; IN_ELIM_THM; IN_NUMSEG;
               IN_IDEAL_GENERATED_SING_EQ]);;

let jordan_module = new_definition
 `jordan_module (f:A ring) c k =
        quotient_module (ring_module (poly_ring f (:1)))
         (ideal_generated (poly_ring f (:1))
           {ring_pow (poly_ring f (:1))
              (poly_sub f (poly_var f one) (poly_const f c)) k})`;;

let JORDAN_FORM = prove
 (`!f (M:B group#(A->B->B)) h.
        field f /\ module f M /\ finitely_generated_module f M /\
        module_homomorphism f (M,M) h
        ==> ((?m c k.
                (!j. 1 <= j /\ j <= m
                     ==> c j IN ring_carrier f /\ 1 <= k j) /\
                isomorphic_module (poly_ring f (:1))
                 (endomorphism_poly_module f M h,
                  sum_module (1..m) (\j. jordan_module f (c j) (k j)))) <=>
             poly_splits f (module_minimal_polynomial f M h))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_POLY_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`f:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`]
    MODULE_MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `mp = module_minimal_polynomial (f:A ring)
                     (G:B group,(e:A->B->B)) (h:B->B)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(mp:(1->num)->A = poly_0 f)` ASSUME_TAC THENL
   [MATCH_MP_TAC MONIC_IMP_NONZERO THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; RING_POLYNOMIAL];
    ALL_TAC] THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM; jordan_module] THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `c:num->A`; `k:num->num`] THEN
    STRIP_TAC THEN MATCH_MP_TAC POLY_SPLITS_DIVISOR THEN
    EXISTS_TAC
     `ring_product (poly_ring f (:1)) (1..m)
       (\j. ring_pow (poly_ring f (:1))
             (poly_sub f (poly_var f one) (poly_const f ((c:num->A) j)))
             ((k:num->num) j))` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MONIC_IMP_NONZERO THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
      REWRITE_TAC[RING_POLYNOMIAL; RING_PRODUCT] THEN
      MATCH_MP_TAC MONIC_POLY_PRODUCT THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; GSYM RING_POLYNOMIAL] THEN
      REWRITE_TAC[POLY_RING_CLAUSES] THEN
      ASM_SIMP_TAC[MONIC_POLY_POW; RING_POLYNOMIAL_POW; MONIC_X_MINUS_A;
                   RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
                   RING_POLYNOMIAL_CONST];
      MATCH_MP_TAC POLY_SPLITS_PRODUCT THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; POLY_RING_CLAUSES] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      SPEC_TAC(`(k:num->num) j`,`n:num`) THEN INDUCT_TAC THEN
      ASM_SIMP_TAC[POLY_POW; POLY_SPLITS_1; POLY_SPLITS_MUL;
                   POLY_SPLITS_X_MINUS_A];
      FIRST_X_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_MODULE_ANNIHILATOR) THEN
      ASM_SIMP_TAC[MODULE_ANNIHILATOR_SUM_MODULE;
                   GSYM IN_IDEAL_GENERATED_SING_EQ] THEN
      DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[IN_ELIM_THM; RING_PRODUCT; IN_NUMSEG;
               MODULE_ANNIHILATOR_QUOTIENT_RING;
               RING_IDEAL_IDEAL_GENERATED] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
      W(fun (_,w) -> MP_TAC(ISPECL
       [`poly_ring (f:A ring) (:1)`; rand(rand w); `{i:num}`; `1..m`]
       RING_DIVIDES_PRODUCT_SUBSET)) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; SING_SUBSET; IN_NUMSEG; RING_PRODUCT_SING;
                   RING_POW; POLY_X_MINUS_A_IN_CARRIER]];
    DISCH_TAC] THEN
  MAP_EVERY (MP_TAC o ISPECL [`f:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`])
   [MODULE_TORSION_ENDOMORPHISM_POLY_MODULE;
    FINITELY_GENERATED_ENDOMORPHISM_POLY_MODULE;
    MODULE_ENDOMORPHISM_POLY_MODULE] THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
  MP_TAC(ISPECL [`f:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`]
    MODULE_MINIMAL_POLYNOMIAL_SUM_QUOTIENT) THEN
  ASM_REWRITE_TAC[ENDOMORPHISM_POLY_MODULE] THEN
  ABBREV_TAC
   `act = poly_extend (f,module_bicommutant f (G,e) h)
           (\a. RESTRICTION (group_carrier G) ((e:A->B->B) a))
           (\v:1. RESTRICTION (group_carrier G) (h:B->B))` THEN
  DISCH_THEN(LABEL_TAC "div") THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `G:B group`;
                 `act:((1->num)->A)->B->B`]
    PID_MODULE_STRUCTURE_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `m:num`
   (X_CHOOSE_THEN `p:num->(1->num)->A` (X_CHOOSE_THEN `k:num->num`
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[TAUT
       `a /\ b /\ c /\ d /\ i ==> g <=>
        i ==> a /\ b /\ c /\ d ==> g`]
      MODULE_TORSION_ISOMORPHIC_PROD_FREE_MODULE))))))) THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= m
        ==> ring_pow (poly_ring f (:1)) ((p:num->(1->num)->A) j) (k j) IN
            ring_carrier(poly_ring f (:1)) /\
            ~(ring_pow (poly_ring f (:1)) (p j) (k j) =
              ring_0(poly_ring f (:1)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SMT_TAC[RING_POW; ring_prime; INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING; FINITE_NUMSEG;
               MODULE_SUM_MODULE; MODULE_QUOTIENT_RING_MODULE;
               RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN(LABEL_TAC "iso" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= m ==> poly_deg f ((p:num->(1->num)->A) j) = 1`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `mp:(1->num)->A`]
      POLY_SPLITS_EQ_IRREDUCIBLES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRIME_IMP_IRREDUCIBLE] THEN
    MATCH_MP_TAC RING_DIVIDES_TRANS THEN
    EXISTS_TAC
     `ring_pow (poly_ring f (:1)) ((p:num->(1->num)->A) j) (k j)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `(p:num->(1->num)->A) j`;
                     `1`; `(k:num->num) j`] RING_DIVIDES_POW_LE) THEN
      ASM_SIMP_TAC[RING_POW_1; RING_PRIME_IN_CARRIER];
      USE_THEN "div" (MP_TAC o SPECL
       [`m:num`;
        `\j. ring_pow (poly_ring f (:1)) ((p:num->(1->num)->A) j) (k j)`]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c:num->A.
      !j. 1 <= j /\ j <= m
          ==> c j IN ring_carrier f /\
              ring_associates (poly_ring f (:1)) ((p:num->(1->num)->A) j)
               (poly_sub f (poly_var f one) (poly_const f (c j)))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC LINEAR_POLY_ASSOCIATE_X_MINUS_A THEN
    ASM_SIMP_TAC[RING_PRIME_IN_CARRIER];
    DISCH_THEN(X_CHOOSE_TAC `c:num->A`)] THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `c:num->A`; `k:num->num`] THEN
  ASM_SIMP_TAC[] THEN
  REMOVE_THEN "iso" (MATCH_MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] ISOMORPHIC_MODULE_TRANS)) THEN
  REWRITE_TAC[jordan_module] THEN
  MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_BIJECTIONS THEN
  MAP_EVERY EXISTS_TAC [`I:num->num`; `I:num->num`] THEN
  REWRITE_TAC[I_THM] THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[ISOMORPHIC_MODULE_REFL]
   `x = y
    ==> isomorphic_module r ((M:C->B group#(A->B->B)) x,M y)`) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) IDEALS_GENERATED_SING_EQ o snd) THEN
  ASM_SIMP_TAC[RING_POW; POLY_X_MINUS_A_IN_CARRIER] THEN
  DISCH_THEN(K ALL_TAC) THEN ONCE_REWRITE_TAC[RING_ASSOCIATES_SYM] THEN
  MATCH_MP_TAC RING_ASSOCIATES_POW THEN ASM_SIMP_TAC[]);;

let JORDAN_FORM_ALGEBRAICALLY_CLOSED = prove
 (`!f (M:B group#(A->B->B)) h.
        algebraically_closed_field f /\ module f M /\
        finitely_generated_module f M /\ module_homomorphism f (M,M) h
        ==> ?m c k.
              (!j. 1 <= j /\ j <= m ==> c j IN ring_carrier f /\ 1 <= k j) /\
              isomorphic_module (poly_ring f (:1))
               (endomorphism_poly_module f M h,
                sum_module (1..m) (\j. jordan_module f (c j) (k j)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[JORDAN_FORM] THEN
  MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_POLY_SPLITS THEN
  ASM_MESON_TAC[MODULE_MINIMAL_POLYNOMIAL]);;

(* ------------------------------------------------------------------------- *)
(* Jordan vectors. In jordan_module f c k = f[X]/((X - c)^k),                *)
(* jordan_vector f c k i is the class of (X - c)^i, a coset of the additive  *)
(* group: the ring_coset of (X - c)^i for the ideal ((X - c)^k)              *)
(* (JORDAN_VECTOR_RING_COSET). X acts on these classes as c plus the shift   *)
(* i |-> i + 1, the class is zero iff k <= i (or the ring is trivial), and   *)
(* the classes for i < k span jordan_module f c k as a module over f (the    *)
(* scalars acting as constant polynomials): in a cyclic module over f[X], a  *)
(* span over f that contains a generator and is stable under X is the whole  *)
(* module (POLY_MODULE_SPAN_VAR_STABLE). All this holds over any ring f.     *)
(* jordan_module f c k is a module for every c and k (for k = 0 the zero     *)
(* module); the other statements ask for c in the carrier of f, so that      *)
(* X - c is a polynomial over f.                                             *)
(* ------------------------------------------------------------------------- *)

let jordan_vector = new_definition
 `jordan_vector (f:A ring) c k i =
        right_coset (ring_additive_group (poly_ring f (:1)))
         (ideal_generated (poly_ring f (:1))
           {ring_pow (poly_ring f (:1))
              (poly_sub f (poly_var f one) (poly_const f c)) k})
         (ring_pow (poly_ring f (:1))
            (poly_sub f (poly_var f one) (poly_const f c)) i)`;;

let JORDAN_VECTOR_RING_COSET = prove
 (`!(f:A ring) c k i.
        c IN ring_carrier f
        ==> jordan_vector f c k i =
            ring_coset (poly_ring f (:1))
             (ideal_generated (poly_ring f (:1))
               {ring_pow (poly_ring f (:1))
                 (poly_sub f (poly_var f one) (poly_const f c)) k})
             (ring_pow (poly_ring f (:1))
               (poly_sub f (poly_var f one) (poly_const f c)) i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[jordan_vector] THEN
  MATCH_MP_TAC RIGHT_COSET_RING_ADDITIVE_GROUP THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SUBSET; RING_POW; POLY_X_MINUS_A_IN_CARRIER]);;

let JORDAN_MODULE_CLAUSES = prove
 (`!(f:A ring) c k.
        module (poly_ring f (:1)) (jordan_module f c k) /\
        group_carrier(FST(jordan_module f c k)) =
          {right_coset (ring_additive_group (poly_ring f (:1)))
            (ideal_generated (poly_ring f (:1))
              {ring_pow (poly_ring f (:1))
                 (poly_sub f (poly_var f one) (poly_const f c)) k}) y |
           y | y IN ring_carrier(poly_ring f (:1))} /\
        (!a i. c IN ring_carrier f /\ a IN ring_carrier(poly_ring f (:1))
               ==> SND(jordan_module f c k) a (jordan_vector f c k i) =
                   right_coset (ring_additive_group (poly_ring f (:1)))
                    (ideal_generated (poly_ring f (:1))
                      {ring_pow (poly_ring f (:1))
                        (poly_sub f (poly_var f one) (poly_const f c)) k})
                    (ring_mul (poly_ring f (:1)) a
                      (ring_pow (poly_ring f (:1))
                        (poly_sub f (poly_var f one) (poly_const f c))
                        i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jordan_module; jordan_vector] THEN
  SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED] THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                 `ideal_generated (poly_ring f (:1))
                   {ring_pow (poly_ring f (:1))
                     (poly_sub f (poly_var f one) (poly_const f (c:A))) k}`]
    QUOTIENT_RING_MODULE_CLAUSES) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER]);;

let JORDAN_VECTOR_IN_CARRIER = prove
 (`!(f:A ring) c k i.
        c IN ring_carrier f
        ==> jordan_vector f c k i IN group_carrier(FST(jordan_module f c k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:A ring`; `c:A`; `k:num`] JORDAN_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[IN_ELIM_THM; jordan_vector] THEN
  EXISTS_TAC
   `ring_pow (poly_ring f (:1))
      (poly_sub f (poly_var f one) (poly_const f (c:A))) i` THEN
  ASM_SIMP_TAC[RING_POW; POLY_X_MINUS_A_IN_CARRIER]);;

let JORDAN_VECTOR_POW = prove
 (`!(f:A ring) c k m i.
        c IN ring_carrier f
        ==> SND(jordan_module f c k)
             (ring_pow (poly_ring f (:1))
                (poly_sub f (poly_var f one) (poly_const f c)) m)
             (jordan_vector f c k i) =
            jordan_vector f c k (m + i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:A ring`; `c:A`; `k:num`] JORDAN_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_POW; POLY_X_MINUS_A_IN_CARRIER] THEN
  ASM_SIMP_TAC[jordan_vector; RING_POW_ADD; POLY_X_MINUS_A_IN_CARRIER]);;

let JORDAN_VECTOR_SHIFT = prove
 (`!(f:A ring) c k i.
        c IN ring_carrier f
        ==> SND(jordan_module f c k) (poly_var f one)
             (jordan_vector f c k i) =
            group_mul (FST(jordan_module f c k))
             (SND(jordan_module f c k) (poly_const f c)
               (jordan_vector f c k i))
             (jordan_vector f c k (i + 1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[jordan_module; jordan_vector] THEN
  ABBREV_TAC `l = poly_sub f (poly_var f one) (poly_const f (c:A))` THEN
  SUBGOAL_THEN `(l:(1->num)->A) IN ring_carrier(poly_ring f (:1))`
  ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (poly_ring f (:1))
     (ring_mul (poly_ring f (:1)) (poly_const f c)
       (ring_pow (poly_ring f (:1)) l i))
     (ring_pow (poly_ring f (:1)) l (i + 1)) =
    ring_mul (poly_ring f (:1)) (poly_var f one)
     (ring_pow (poly_ring f (:1)) (l:(1->num)->A) i)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ADD1; ring_pow] THEN
    SUBGOAL_THEN
     `l = ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f (c:A))`
    SUBST1_TAC THENL
     [EXPAND_TAC "l" THEN REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add (r:B ring) (ring_mul r c p) (ring_mul r (ring_sub r x c) p) =
      ring_mul r x p`) THEN
    ASM_SIMP_TAC[RING_POW; RING_SUB; POLY_VAR_UNIV; POLY_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                 `ideal_generated (poly_ring f (:1))
                   {ring_pow (poly_ring f (:1)) (l:(1->num)->A) k}`]
    QUOTIENT_RING_MODULE_CLAUSES) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; POLY_CONST; POLY_VAR_UNIV; RING_SUB_REFL;
               IN_RING_IDEAL_0; RING_IDEAL_IDEAL_GENERATED]);;

let JORDAN_VECTOR_EQ_0 = prove
 (`!(f:A ring) c k i.
        c IN ring_carrier f
        ==> (jordan_vector f c k i = group_id(FST(jordan_module f c k)) <=>
             trivial_ring f \/ k <= i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[jordan_module; jordan_vector] THEN
  ABBREV_TAC `l = poly_sub f (poly_var f one) (poly_const f (c:A))` THEN
  SUBGOAL_THEN
   `(l:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\ monic f l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN
    ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER; MONIC_X_MINUS_A];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                 `ideal_generated (poly_ring f (:1))
                   {ring_pow (poly_ring f (:1)) (l:(1->num)->A) k}`]
    QUOTIENT_RING_MODULE_CLAUSES) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_POW; IN_IDEAL_GENERATED_SING_EQ] THEN
  ASM_CASES_TAC `trivial_ring(f:A ring)` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `ring_pow (poly_ring f (:1)) (l:(1->num)->A) i =
      ring_0(poly_ring f (:1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[POLY_RING_CLAUSES] THEN
      MATCH_MP_TAC TRIVIAL_RING_POLY_0 THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL];
      ASM_SIMP_TAC[RING_DIVIDES_0; RING_POW]];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`;
                   `ring_pow (poly_ring f (:1)) (l:(1->num)->A) k`;
                   `ring_pow (poly_ring f (:1)) (l:(1->num)->A) i`]
      POLY_DEG_DIVIDES_LE_MONIC) THEN
    ASM_REWRITE_TAC[GSYM POLY_POW_ALT] THEN
    SUBGOAL_THEN `ring_polynomial f (l:(1->num)->A)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
    ASM_SIMP_TAC[MONIC_POLY_POW; POLY_DEG_POW_MONIC; MONIC_IMP_NONZERO;
                 RING_POLYNOMIAL_POW] THEN
    EXPAND_TAC "l" THEN ASM_SIMP_TAC[POLY_DEG_X_MINUS_A; MULT_CLAUSES];
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC o
      GEN_REWRITE_RULE I [LE_EXISTS]) THEN
    ASM_SIMP_TAC[RING_POW_ADD; ring_divides; RING_POW; RING_MUL] THEN
    ASM_SMT_TAC[RING_POW]]);;

(* If a scalar a of a module acts on w(0), ..., w(k-1) as c plus the shift   *)
(* to the index below (and as c alone on w(0)), it acts on them by the upper *)
(* Jordan block with c: a (w u) is the sum of the entries of the column u    *)
(* times the w(t). So X acts in this way on the Jordan vectors of            *)
(* jordan_module f c k listed backwards (JORDAN_VECTOR_MATRIX).              *)
let MODULE_SHIFT_MATRIX = prove
 (`!r (M:B group#(A->B->B)) a c (w:num->B) k u.
        module r M /\ c IN ring_carrier r /\
        (!t. t < k ==> w t IN group_carrier(FST M)) /\ u < k /\
        SND M a (w u) =
        group_mul (FST M) (SND M c (w u))
                  (if u = 0 then group_id(FST M) else w(u - 1))
        ==> SND M a (w u) =
            group_sum (FST M) {t | t < k}
             (\t. SND M (if u = t then c else if u = t + 1 then ring_1 r
                         else ring_0 r) (w t))`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN) THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST M) {t | t < k}
     (\t. group_mul (FST M)
           (if t = u then SND(M:B group#(A->B->B)) c (w u)
            else group_id(FST M))
           (if t = u - 1 then if u = 0 then group_id(FST M) else w(u - 1)
            else group_id(FST M)))` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_MUL o
      rand o snd) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[GROUP_SUM_DELTA; IN_ELIM_THM] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
      ASM_SIMP_TAC[GROUP_ID; MODULE_SMUL_GEN; ARITH_RULE
       `u < k /\ ~(u = 0) ==> u - 1 < k`];
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[MODULE_SMUL_GEN; ARITH_RULE `u < k ==> u - 1 < k`] THEN
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[GROUP_ID; ARITH_RULE `u < k ==> u - 1 < k`]];
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `t:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_CASES_TAC `t:num = u` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_CASES_TAC `u = 0` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC;
        ASM_SIMP_TAC[ARITH_RULE `~(u = 0) ==> ~(u = u - 1)`]] THEN
      ASM_SIMP_TAC[COND_ID; GROUP_MUL_RID; MODULE_SMUL_GEN];
      ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `u = t + 1` THENL
       [ASM_REWRITE_TAC[ADD_SUB; ADD_EQ_0; ARITH_EQ; ARITH_RULE
          `~(t + 1 = t)`] THEN
        ASM_SIMP_TAC[MODULE_1_SMUL_GEN; GROUP_MUL_LID];
        ASM_CASES_TAC `u = 0` THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[ARITH_RULE
         `~(u = 0) /\ ~(u = t + 1) ==> ~(t = u - 1)`] THEN
        ASM_SIMP_TAC[MODULE_0_SMUL_GEN; GROUP_MUL_LID; GROUP_ID;
                     COND_ID]]]]);;

let JORDAN_VECTOR_MATRIX = prove
 (`!(f:A ring) c k u.
        c IN ring_carrier f /\ u < k
        ==> SND(jordan_module f c k) (poly_var f one)
             (jordan_vector f c k (k - 1 - u)) =
            group_sum (FST(jordan_module f c k)) {t | t < k}
             (\t. SND(jordan_module f c k)
                   (poly_const f (if u = t then c
                                  else if u = t + 1 then ring_1 f
                                  else ring_0 f))
                   (jordan_vector f c k (k - 1 - t)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring (f:A ring) (:1)`; `jordan_module (f:A ring) c k`;
    `poly_var (f:A ring) one`; `poly_const (f:A ring) c:(1->num)->A`;
    `\t. jordan_vector (f:A ring) c k (k - 1 - t)`; `k:num`; `u:num`]
   MODULE_SHIFT_MATRIX) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[JORDAN_VECTOR_IN_CARRIER; POLY_CONST; JORDAN_VECTOR_SHIFT;
                 JORDAN_MODULE_CLAUSES] THEN
    AP_TERM_TAC THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[JORDAN_VECTOR_EQ_0] THEN DISJ2_TAC THEN ASM_ARITH_TAC;
      AP_TERM_TAC THEN ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    X_GEN_TAC `t:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `u:num = t` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `u = t + 1` THEN
    ASM_REWRITE_TAC[POLY_CONST_0; POLY_CONST_1; POLY_RING_CLAUSES]]);;

let POLY_MODULE_SPAN_VAR_STABLE = prove
 (`!(f:A ring) (M:B group#(((1->num)->A)->B->B)) s g.
        module (poly_ring f (:1)) M /\
        (!y. y IN s
             ==> SND M (poly_var f one) y IN
                 module_span f (restrict_scalars (poly_const f) M) s) /\
        g IN module_span f (restrict_scalars (poly_const f) M) s /\
        (!x. x IN group_carrier(FST M)
             ==> ?p. p IN ring_carrier(poly_ring f (:1)) /\ x = SND M p g)
        ==> module_span f (restrict_scalars (poly_const f) M) s =
            group_carrier(FST M)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `S = module_span f
         (restrict_scalars (poly_const f) (M:B group#(((1->num)->A)->B->B)))
         s` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "var")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gen")))) THEN
  MP_TAC(ISPECL
   [`f:A ring`;
    `restrict_scalars (poly_const f) (M:B group#(((1->num)->A)->B->B))`;
    `s:B->bool`] SUBMODULE_MODULE_SPAN) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN
    EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    ASM_REWRITE_TAC[submodule; subgroup_of; SUBSET; RESTRICT_SCALARS] THEN
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring f (:1))
        ==> !y. y IN S ==> SND (M:B group#(((1->num)->A)->B->B)) p y IN S`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN
    REWRITE_TAC[FORALL_ONE_THM; IN_UNIV] THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL
     [ALL_TAC; REPEAT STRIP_TAC THEN MODULE_ASM_SIMP_TAC[]] THEN
    SUBGOAL_THEN
     `S SUBSET
      {y | y IN group_carrier(FST M) /\
           SND (M:B group#(((1->num)->A)->B->B)) (poly_var f one) y IN S}`
    MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    EXPAND_TAC "S" THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN
    ASM_REWRITE_TAC[submodule; subgroup_of; SUBSET; RESTRICT_SCALARS;
                    IN_ELIM_THM; IN_INTER] THEN
    MODULE_ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; POLY_VAR_UNIV;
                        POLY_CONST] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `y:B`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`poly_var (f:A ring) one`; `poly_const (f:A ring) a:(1->num)->A`;
      `y:B`] o
     MATCH_MP (MODULE_VAR_RULE MODULE_SMUL_SMUL_SYM)) THEN
    ASM_SIMP_TAC[POLY_VAR_UNIV; POLY_CONST];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REMOVE_THEN "gen" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

let JORDAN_MODULE_SPAN = prove
 (`!(f:A ring) c k.
        c IN ring_carrier f /\ 1 <= k
        ==> module_span f
             (restrict_scalars (poly_const f) (jordan_module f c k))
             (IMAGE (jordan_vector f c k) {i | i < k}) =
            group_carrier(FST(jordan_module f c k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module (poly_ring f (:1)) (jordan_module (f:A ring) c k)`
  ASSUME_TAC THENL [ASM_MESON_TAC[JORDAN_MODULE_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`;
    `restrict_scalars (poly_const f) (jordan_module (f:A ring) c k)`]
   (MODULE_VAR_RULE MODULE_SPAN_CLOSED)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN
    EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    REWRITE_TAC[RESTRICT_SCALARS] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `!i. i < k
        ==> jordan_vector f c k i IN
            module_span f
             (restrict_scalars (poly_const f) (jordan_module (f:A ring) c k))
             (IMAGE (jordan_vector f c k) {i | i < k})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SPAN_INC_GEN THEN
    ASM_SIMP_TAC[RESTRICT_SCALARS; JORDAN_VECTOR_IN_CARRIER; IN_IMAGE;
                 IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC POLY_MODULE_SPAN_VAR_STABLE THEN
  EXISTS_TAC `jordan_vector (f:A ring) c k 0` THEN
  ASM_SIMP_TAC[FORALL_IN_IMAGE; IN_ELIM_THM; LE_1; JORDAN_VECTOR_SHIFT] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `i + 1 < k` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `jordan_vector f c k (i + 1) =
      group_id(FST(jordan_module (f:A ring) c k))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[JORDAN_VECTOR_EQ_0] THEN DISJ2_TAC THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[]];
    MP_TAC(SPECL [`f:A ring`; `c:A`; `k:num`] JORDAN_MODULE_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `y:(1->num)->A` THEN
    DISCH_TAC THEN EXISTS_TAC `y:(1->num)->A` THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[RING_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* Independence of nilpotent strings, and Jordan bases. If l^k kills g and   *)
(* no scalar but 0 kills l^(k-1) g, the vectors l^i g for i < k are distinct *)
(* and independent over f (by induction on i, apply l^(k-1-i) to a relation  *)
(* whose coefficients below i are 0). So the Jordan vectors for i < k form a *)
(* basis of jordan_module f c k over f, with k elements: if (X - c)^k        *)
(* divides a (X - c)^(k-1), a polynomial of degree less than k, then that is *)
(* 0, and so a = 0. Here f is any ring that is not trivial.                  *)
(* ------------------------------------------------------------------------- *)

let POLY_MODULE_NILPOTENT_INDEPENDENT = prove
 (`!(f:A ring) (M:B group#(((1->num)->A)->B->B)) l g k.
        ~trivial_ring f /\ module (poly_ring f (:1)) M /\
        l IN ring_carrier(poly_ring f (:1)) /\ g IN group_carrier(FST M) /\
        SND M (ring_pow (poly_ring f (:1)) l k) g = group_id(FST M) /\
        (!a. a IN ring_carrier f /\
             SND M (poly_const f a)
                   (SND M (ring_pow (poly_ring f (:1)) l (k - 1)) g) =
             group_id(FST M)
             ==> a = ring_0 f)
        ==> (!i j. i < k /\ j < k /\
                   SND M (ring_pow (poly_ring f (:1)) l i) g =
                   SND M (ring_pow (poly_ring f (:1)) l j) g
                   ==> i = j) /\
            module_independent f (restrict_scalars (poly_const f) M)
             (IMAGE (\i. SND M (ring_pow (poly_ring f (:1)) l i) g)
                    {i | i < k})`,
  REWRITE_TAC[FORALL_PAIR_THM; restrict_scalars; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`f:A ring`; `G:B group`; `e:((1->num)->A)->B->B`; `l:(1->num)->A`;
    `g:B`; `k:num`] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "top" o ONCE_REWRITE_RULE
   [TAUT `p /\ q ==> r <=> p /\ ~r ==> ~q`]) THEN
  SUBGOAL_THEN `module f (G,\a. (e:((1->num)->A)->B->B) (poly_const f a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; ETA_AX];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = \i. (e:((1->num)->A)->B->B) (ring_pow (poly_ring f (:1)) l i) g` THEN
  SUBGOAL_THEN
   `!i. (e:((1->num)->A)->B->B) (ring_pow (poly_ring f (:1)) l i) g = w i`
  (LABEL_TAC "w") THENL [EXPAND_TAC "w" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. (w:num->B) i IN group_carrier G) /\
    (!m i. (e:((1->num)->A)->B->B) (ring_pow (poly_ring f (:1)) l m) (w i) =
           w (m + i))`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pow")) THENL
   [REMOVE_THEN "w" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MODULE_ASM_SIMP_TAC[RING_POW; RING_POW_ADD];
    ALL_TAC] THEN
  REMOVE_THEN "w" (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `!i. k <= i ==> (w:num->B) i = group_id G` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `i:num = (i - k) + k` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REMOVE_THEN "pow" (fun th -> REWRITE_TAC[GSYM th])] THEN
    ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. i < j /\ j < k ==> ~((w:num->B) i = w j)` ASSUME_TAC
  THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN(MP_TAC o AP_TERM
     `(e:((1->num)->A)->B->B)
      (ring_pow (poly_ring f (:1)) l (k - 1 - i))`) THEN
    ASM_SIMP_TAC[ARITH_RULE
     `i < j /\ j < k
      ==> k - 1 - i + i = k - 1 /\ k <= k - 1 - i + j`] THEN
    DISCH_TAC THEN REMOVE_THEN "top" (MP_TAC o SPEC `ring_1 (f:A ring)`) THEN
    ASM_REWRITE_TAC[RING_1; GSYM TRIVIAL_RING_10] THEN
    MODULE_ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LT_CASES]; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_INDEPENDENT_IMAGE_INJECTIVE THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LT_CASES]; ALL_TAC] THEN
  X_GEN_TAC `x:num->A` THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `i:num` THEN REPEAT STRIP_TAC THEN
  REMOVE_THEN "top" (MP_TAC o SPEC `(x:num->A) i`) THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC(TAUT `q ==> (~p ==> ~q) ==> p`) THEN
  MP_TAC(ISPECL
   [`poly_ring (f:A ring) (:1)`; `G:B group`; `e:((1->num)->A)->B->B`;
    `ring_pow (poly_ring f (:1)) (l:(1->num)->A) (k - 1 - i)`;
    `{j:num | j < k}`;
    `\j. (e:((1->num)->A)->B->B) (poly_const f ((x:num->A) j)) (w j)`]
   MODULE_SMUL_GROUP_SUM) THEN
  MODULE_ASM_SIMP_TAC[RING_POW; FINITE_RESTRICT; FINITE_NUMSEG_LT;
                      IN_ELIM_THM] THEN
  DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum G {j | j < k}
     (\j. if j = i
          then (e:((1->num)->A)->B->B) (poly_const f ((x:num->A) i))
                 (w (k - 1))
          else group_id G)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_SUM_DELTA; IN_ELIM_THM] THEN MODULE_ASM_SIMP_TAC[];
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:num`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `G:B group`;
                 `e:((1->num)->A)->B->B`] MODULE_SMUL_SMUL_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) th o rand o snd)) THEN
  ASM_SIMP_TAC[RING_POW; POLY_CONST] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `j:num = i` THEN
  ASM_SIMP_TAC[ARITH_RULE `i < k ==> k - 1 - i + i = k - 1`] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP
   (ARITH_RULE `~(j:num = i) ==> j < i \/ i < j`)) THEN
  MODULE_ASM_SIMP_TAC[ARITH_RULE `i < j /\ j < k ==> k <= k - 1 - i + j`]);;

let JORDAN_MODULE_BASIS = prove
 (`!(f:A ring) c k.
        ~trivial_ring f /\ c IN ring_carrier f /\ 1 <= k
        ==> module_basis f
             (restrict_scalars (poly_const f) (jordan_module f c k))
             (IMAGE (jordan_vector f c k) {i | i < k}) /\
            IMAGE (jordan_vector f c k) {i | i < k} HAS_SIZE k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `jordan_module (f:A ring) c k`;
                 `poly_sub f (poly_var f one) (poly_const f (c:A))`;
                 `jordan_vector (f:A ring) c k 0`; `k:num`]
    POLY_MODULE_NILPOTENT_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[JORDAN_MODULE_CLAUSES];
      ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER];
      ASM_SIMP_TAC[JORDAN_VECTOR_IN_CARRIER];
      ASM_SIMP_TAC[JORDAN_VECTOR_POW; ADD_CLAUSES; JORDAN_VECTOR_EQ_0;
                   LE_REFL];
      ALL_TAC] THEN
    X_GEN_TAC `a:A` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[JORDAN_VECTOR_POW; ADD_CLAUSES] THEN
    REWRITE_TAC[jordan_vector; jordan_module] THEN
    ABBREV_TAC `l = poly_sub f (poly_var f one) (poly_const f (c:A))` THEN
    SUBGOAL_THEN
     `(l:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
      ring_polynomial f l /\ monic f l /\ poly_deg f l = 1`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "l" THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL; POLY_X_MINUS_A_IN_CARRIER;
                   MONIC_X_MINUS_A; POLY_DEG_X_MINUS_A];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                   `ideal_generated (poly_ring f (:1))
                     {ring_pow (poly_ring f (:1)) (l:(1->num)->A) k}`]
      QUOTIENT_RING_MODULE_CLAUSES) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[th; RING_POW; RING_MUL; POLY_CONST;
                   IN_IDEAL_GENERATED_SING_EQ]) THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`f:A ring`; `poly_pow f (l:(1->num)->A) k`;
      `poly_mul f (poly_const f (a:A)) (poly_pow f (l:(1->num)->A) (k - 1))`]
     POLY_DEG_DIVIDES_LE_MONIC) THEN
    ASM_SIMP_TAC[MONIC_POLY_POW; POLY_DEG_POW_MONIC; MULT_CLAUSES] THEN
    MP_TAC(ISPECL
     [`f:A ring`; `a:A`; `poly_pow f (l:(1->num)->A) (k - 1)`; `k - 1`]
     POLY_DEG_CMUL_LE) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_POW; POLY_DEG_POW_MONIC; MULT_CLAUSES;
                 LE_REFL] THEN
    ASM_CASES_TAC
     `poly_mul f (poly_const f (a:A)) (poly_pow f (l:(1->num)->A) (k - 1)) =
      poly_0 f`
    THENL
     [REPEAT(DISCH_THEN(K ALL_TAC)) THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `coeff (k - 1):((1->num)->A)->A`) THEN
      ASM_SIMP_TAC[POLY_MUL_CONST; RING_POLYNOMIAL_POW; COEFF_POLY_0] THEN
      MP_TAC(ISPECL [`f:A ring`; `l:(1->num)->A`; `k - 1`]
        MONIC_POLY_POW) THEN
      ASM_SIMP_TAC[monic; POLY_DEG_POW_MONIC; MULT_CLAUSES] THEN
      REWRITE_TAC[coeff] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MUL_RID];
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `~(p /\ q) ==> p ==> q ==> r`) THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[JORDAN_VECTOR_POW; ADD_CLAUSES] THEN
  REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[module_basis; JORDAN_MODULE_SPAN; RESTRICT_SCALARS] THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; HAS_SIZE_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* Eigenvalues and the minimal polynomial. X - c kills y in the r[X]-module  *)
(* of h iff h y = c y (ENDOMORPHISM_POLY_MODULE_X_MINUS_C). Each eigenvalue  *)
(* c gives a factor X - c of the minimal polynomial (otherwise, by Bezout, 1 *)
(* would kill an eigenvector). Conversely, if the minimal polynomial is not  *)
(* 0 and X - c divides it with quotient q, then q does not kill M and X - c  *)
(* kills q M: so c is an eigenvalue                                          *)
(* (ENDOMORPHISM_EIGENVALUE_DIVIDES_MINIMAL_POLYNOMIAL_EQ). For a finitely   *)
(* generated module over a field the eigenvalues are also the roots of the   *)
(* characteristic polynomial (ENDOMORPHISM_EIGENVALUE_MODULE_CHARPOLY): its  *)
(* value at c is the determinant of c - h, which is 0 iff c - h is not       *)
(* injective. If M has a basis of eigenvectors the minimal polynomial is the *)
(* product of the X - c over its roots c                                     *)
(* (MODULE_MINIMAL_POLYNOMIAL_EIGENBASIS_ROOTS), the (finitely many)         *)
(* distinct eigenvalues: that product kills the basis, so the minimal        *)
(* polynomial divides it, and its factors are pairwise coprime divisors of   *)
(* the minimal polynomial.                                                   *)
(* ------------------------------------------------------------------------- *)

let ENDOMORPHISM_POLY_MODULE_X_MINUS_C = prove
 (`!r (M:B group#(A->B->B)) h c y.
        module r M /\ module_homomorphism r (M,M) h /\
        c IN ring_carrier r /\ y IN group_carrier(FST M)
        ==> (SND(endomorphism_poly_module r M h)
              (poly_sub r (poly_var r one) (poly_const r c)) y =
             group_id(FST M) <=>
             h y = SND M c y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULE_ENDOMORPHISM_POLY_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_sub r (poly_var r one) (poly_const r c) =
    ring_sub (poly_ring r (:1)) (poly_var r one) (poly_const r (c:A))`
  SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  MODULE_ASM_SIMP_TAC[FST_ENDOMORPHISM_POLY_MODULE; POLY_VAR_UNIV; POLY_CONST;
                      ENDOMORPHISM_POLY_MODULE_VAR;
                      ENDOMORPHISM_POLY_MODULE_CONST] THEN
  MATCH_MP_TAC GROUP_DIV_EQ_ID THEN MODULE_ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]);;

let ENDOMORPHISM_EIGENVALUE_DIVIDES_MINIMAL_POLYNOMIAL = prove
 (`!f (M:B group#(A->B->B)) h c v.
        field f /\ module f M /\ module_homomorphism f (M,M) h /\
        c IN ring_carrier f /\ v IN group_carrier(FST M) /\
        ~(v = group_id(FST M)) /\ h v = SND M c v
        ==> ring_divides (poly_ring f (:1))
             (poly_sub f (poly_var f one) (poly_const f c))
             (module_minimal_polynomial f M h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`f:A ring`; `M:B group#(A->B->B)`; `h:B->B`]
    MODULE_MINIMAL_POLYNOMIAL_IN_CARRIER) THEN
  ABBREV_TAC
   `mp = module_minimal_polynomial (f:A ring) (M:B group#(A->B->B)) h` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `M:B group#(A->B->B)`; `h:B->B`;
                 `mp:(1->num)->A`] MODULE_MINIMAL_POLYNOMIAL_DIVIDES) THEN
  MP_TAC(ISPECL [`f:A ring`; `M:B group#(A->B->B)`; `h:B->B`; `c:A`; `v:B`]
    ENDOMORPHISM_POLY_MODULE_X_MINUS_C) THEN
  MP_TAC(ISPECL [`f:A ring`; `M:B group#(A->B->B)`; `h:B->B`]
    MODULE_ENDOMORPHISM_POLY_MODULE) THEN
  MP_TAC(ISPECL [`f:A ring`; `M:B group#(A->B->B)`; `h:B->B`]
    FST_ENDOMORPHISM_POLY_MODULE) THEN
  ASM_REWRITE_TAC[RING_DIVIDES_REFL] THEN
  ABBREV_TAC
   `P = endomorphism_poly_module (f:A ring) (M:B group#(A->B->B)) h` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                 `poly_sub f (poly_var f one) (poly_const f (c:A))`;
                 `mp:(1->num)->A`] RING_IRREDUCIBLE_DIVIDES_OR_COPRIME) THEN
  ASM_SIMP_TAC[RING_IRREDUCIBLE_X_MINUS_A] THEN
  MATCH_MP_TAC(TAUT `~q ==> p \/ q ==> p`) THEN
  ASM_SIMP_TAC[BEZOUT_RING_COPRIME; PID_IMP_BEZOUT_RING; PID_POLY_RING;
               POLY_X_MINUS_A_IN_CARRIER; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:(1->num)->A`; `w:(1->num)->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "bezout"))) THEN
  SUBGOAL_THEN
   `SND (P:B group#(((1->num)->A)->B->B)) (ring_1(poly_ring f (:1))) v =
    group_id(FST P)`
  MP_TAC THENL
   [REMOVE_THEN "bezout" (SUBST1_TAC o SYM); MODULE_ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `ring_mul (poly_ring f (:1))
     (poly_sub f (poly_var f one) (poly_const f c)) u =
    ring_mul (poly_ring f (:1)) u
     (poly_sub f (poly_var f one) (poly_const f (c:A)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER];
    MODULE_ASM_SIMP_TAC[RING_MUL; POLY_X_MINUS_A_IN_CARRIER; GROUP_MUL_LID;
                        GROUP_ID]]);;

let ENDOMORPHISM_EIGENVALUE_DIVIDES_MINIMAL_POLYNOMIAL_EQ = prove
 (`!f (M:B group#(A->B->B)) h c.
        field f /\ module f M /\ module_homomorphism f (M,M) h /\
        c IN ring_carrier f /\
        ~(module_minimal_polynomial f M h = poly_0 f)
        ==> ((?v. v IN group_carrier(FST M) /\ ~(v = group_id(FST M)) /\
                  h v = SND M c v) <=>
             ring_divides (poly_ring f (:1))
              (poly_sub f (poly_var f one) (poly_const f c))
              (module_minimal_polynomial f M h))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC ENDOMORPHISM_EIGENVALUE_DIVIDES_MINIMAL_POLYNOMIAL THEN
    EXISTS_TAC `v:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `M:B group#(A->B->B)`; `h:B->B`]
    MODULE_MINIMAL_POLYNOMIAL_DIVIDES) THEN
  MP_TAC(ISPECL [`f:A ring`; `M:B group#(A->B->B)`; `h:B->B`; `c:A`]
    ENDOMORPHISM_POLY_MODULE_X_MINUS_C) THEN
  MP_TAC(ISPECL [`f:A ring`; `M:B group#(A->B->B)`; `h:B->B`]
    MODULE_ENDOMORPHISM_POLY_MODULE) THEN
  MP_TAC(ISPECL [`f:A ring`; `M:B group#(A->B->B)`; `h:B->B`]
    FST_ENDOMORPHISM_POLY_MODULE) THEN
  MP_TAC(ISPECL [`f:A ring`; `M:B group#(A->B->B)`; `h:B->B`]
    MODULE_MINIMAL_POLYNOMIAL_IN_CARRIER) THEN
  SUBGOAL_THEN
   `poly_sub f (poly_var f one) (poly_const f (c:A)) IN
    ring_carrier(poly_ring f (:1)) /\
    monic f (poly_sub f (poly_var f one) (poly_const f c)) /\
    poly_deg f (poly_sub f (poly_var f one) (poly_const f c)) = 1`
  MP_TAC THENL
   [ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER; MONIC_X_MINUS_A;
                 POLY_DEG_X_MINUS_A; FIELD_IMP_NONTRIVIAL_RING];
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC
   `mp = module_minimal_polynomial f (M:B group#(A->B->B)) h` THEN
  ABBREV_TAC `l = poly_sub f (poly_var f one) (poly_const f (c:A))` THEN
  ABBREV_TAC
   `P = endomorphism_poly_module (f:A ring) (M:B group#(A->B->B)) h` THEN
  STRIP_TAC THEN DISCH_TAC THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "eig") THEN
  DISCH_THEN(LABEL_TAC "div") THEN
  GEN_REWRITE_TAC LAND_CONV [ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(1->num)->A` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `~(q:(1->num)->A = poly_0 f)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(mp:(1->num)->A = poly_0 f)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `l:(1->num)->A`]
      RING_MUL_RZERO) THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `~ring_divides (poly_ring f (:1)) (mp:(1->num)->A) q`
  MP_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `(:1)`; `mp:(1->num)->A`; `q:(1->num)->A`]
      POLY_DEG_DIVIDES_LE) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; NOT_LE] THEN
    MP_TAC(ISPECL [`f:A ring`; `l:(1->num)->A`; `q:(1->num)->A`]
      POLY_DEG_LMUL_MONIC) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL; POLY_RING_CLAUSES] THEN
    ARITH_TAC;
    USE_THEN "div" (fun th -> ASM_SIMP_TAC[th; NOT_FORALL_THM; NOT_IMP])] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `SND (P:B group#(((1->num)->A)->B->B)) q x` THEN
  REMOVE_THEN "eig" (fun th -> MODULE_ASM_SIMP_TAC[GSYM th]) THEN
  REMOVE_THEN "div" (MP_TAC o SPEC `mp:(1->num)->A`) THEN
  ASM_SIMP_TAC[RING_DIVIDES_REFL] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B`) THEN MODULE_ASM_SIMP_TAC[]);;

let ENDOMORPHISM_EIGENVALUE_MODULE_CHARPOLY = prove
 (`!f (M:B group#(A->B->B)) h c.
        field f /\ module f M /\ finitely_generated_module f M /\
        module_homomorphism f (M,M) h /\ c IN ring_carrier f
        ==> ((?v. v IN group_carrier(FST M) /\ ~(v = group_id(FST M)) /\
                  h v = SND M c v) <=>
             poly_eval f (module_charpoly f M h) c = ring_0 f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `finite_free_module f (M:B group#(A->B->B))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_VAR_RULE FINITELY_GENERATED_MODULE_FINITE_BASIS];
    ASM_SIMP_TAC[MODULE_CHARPOLY_EVAL]] THEN
  ABBREV_TAC
   `u = \x:B. group_div (FST M) (SND(M:B group#(A->B->B)) c x) (h x)` THEN
  SUBGOAL_THEN
   `module_homomorphism (f:A ring) (M,M) (u:B->B) /\
    !v. v IN group_carrier(FST M)
        ==> (u v = group_id(FST(M:B group#(A->B->B))) <=> h v = SND M c v)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV_GEN THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN; ETA_AX];
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN
      MATCH_MP_TAC GROUP_DIV_EQ_ID THEN
      ASM_MESON_TAC[MODULE_SMUL_GEN; MODULE_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `~module_isomorphism (f:A ring) (M:B group#(A->B->B),M) (u:B->B)` THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[GSYM MODULE_DET_UNIT; FIELD_UNIT; MODULE_DET]] THEN
  ASM_SIMP_TAC[GSYM MODULE_MONOMORPHISM_EPIMORPHISM;
               MODULE_VAR_RULE
                MODULE_ENDOMORPHISM_SURJECTIVE_IFF_INJECTIVE] THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_ALT] THEN ASM_MESON_TAC[]);;

let MODULE_MINIMAL_POLYNOMIAL_EIGENBASIS_ROOTS = prove
 (`!f (M:B group#(A->B->B)) h b.
        field f /\ module f M /\ finitely_generated_module f M /\
        module_homomorphism f (M,M) h /\ module_basis f M b /\
        (!v. v IN b ==> ?c. c IN ring_carrier f /\ h v = SND M c v)
        ==> module_minimal_polynomial f M h =
            ring_product (poly_ring f (:1))
             {c | c IN ring_carrier f /\
                  poly_eval f (module_minimal_polynomial f M h) c = ring_0 f}
             (\c. poly_sub f (poly_var f one) (poly_const f c))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; MODULE_BASIS_PAIR] THEN
  MAP_EVERY X_GEN_TAC
   [`f:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`; `b:B->bool`] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "eig") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_NONTRIVIAL_RING) THEN
  MP_TAC(ISPECL [`f:A ring`; `(G:B group,(e:A->B->B))`; `b:B->bool`]
    MODULE_INDEPENDENT_NONZERO) THEN
  MP_TAC(ISPECL [`f:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`]
    MODULE_MINIMAL_POLYNOMIAL) THEN
  MP_TAC(ISPECL [`f:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`]
    MODULE_MINIMAL_POLYNOMIAL_DIVIDES) THEN
  MP_TAC(ISPECL [`f:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`]
    ENDOMORPHISM_EIGENVALUE_DIVIDES_MINIMAL_POLYNOMIAL) THEN
  MP_TAC(ISPECL [`f:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`]
    MODULE_HOMOMORPHISM_ENDOMORPHISM_POLY_MODULE_SCALAR) THEN
  MP_TAC(ISPECL [`f:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`]
    ENDOMORPHISM_POLY_MODULE_X_MINUS_C) THEN
  MP_TAC(ISPECL [`f:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`]
    MODULE_ENDOMORPHISM_POLY_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  ABBREV_TAC `mp = module_minimal_polynomial f (G:B group,(e:A->B->B)) h` THEN
  REWRITE_TAC[ENDOMORPHISM_POLY_MODULE; SND] THEN
  ABBREV_TAC
   `act = poly_extend (f,module_bicommutant f (G,e) h)
           (\a. RESTRICTION (group_carrier G) ((e:A->B->B) a))
           (\v:1. RESTRICTION (group_carrier G) (h:B->B))` THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "xc") THEN DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "eigdiv") THEN DISCH_THEN(LABEL_TAC "div") THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP (MESON[]
   `~((z:B) IN b) ==> !v. v IN b ==> ~(v = z)`)) THEN
  MP_TAC(ISPECL [`f:A ring`; `mp:(1->num)->A`] POLY_ROOT_BOUND) THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MONIC_IMP_NONZERO THEN ASM_REWRITE_TAC[RING_POLYNOMIAL];
    DISCH_THEN(LABEL_TAC "fin" o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `!c. c IN {c | c IN ring_carrier f /\
                  poly_eval f (mp:(1->num)->A) c = ring_0 f} <=>
        c IN ring_carrier f /\
        ring_divides (poly_ring f (:1))
         (poly_sub f (poly_var f one) (poly_const f c)) mp`
  MP_TAC THENL
   [X_GEN_TAC `c:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(c:A) IN ring_carrier f` THEN
    ASM_SIMP_TAC[POLY_DIVIDES_X_MINUS_ROOT_EQ];
    REMOVE_THEN "fin" MP_TAC] THEN
  SPEC_TAC
   (`{c | c IN ring_carrier f /\ poly_eval f (mp:(1->num)->A) c = ring_0 f}`,
    `R:A->bool`) THEN
  GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(LABEL_TAC "R") THEN
  ABBREV_TAC
   `q = ring_product (poly_ring f (:1)) R
         (\c. poly_sub f (poly_var f one) (poly_const f (c:A)))` THEN
  SUBGOAL_THEN `q IN ring_carrier(poly_ring (f:A ring) (:1)) /\ monic f q`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[RING_PRODUCT] THEN
    MATCH_MP_TAC MONIC_POLY_PRODUCT THEN
    ASM_SIMP_TAC[MONIC_X_MINUS_A; RING_POLYNOMIAL_X_MINUS_A];
    ALL_TAC] THEN
  MATCH_MP_TAC MONIC_ASSOCIATES_EQ THEN EXISTS_TAC `f:A ring` THEN
  ASM_REWRITE_TAC[ring_associates] THEN CONJ_TAC THENL
   [USE_THEN "div" (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL
     [`f:A ring`; `G:B group`; `e:A->B->B`; `G:B group`; `e:A->B->B`;
      `(act:((1->num)->A)->B->B) q`; `\x:B. group_id (G:B group)`;
      `b:B->bool`] MODULE_HOMOMORPHISMS_EQ_ON_SPAN) THEN
    ASM_SIMP_TAC[REWRITE_RULE[FST] (ISPECL [`f:A ring`;
                  `(G:B group,(e:A->B->B))`; `(G:B group,(e:A->B->B))`]
                 MODULE_HOMOMORPHISM_ZERO)] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `v:B` THEN STRIP_TAC THEN
    REMOVE_THEN "eig" (MP_TAC o SPEC `v:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(c:A) IN R` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "eigdiv" MATCH_MP_TAC THEN
      EXISTS_TAC `v:B` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "xc" (MP_TAC o SPECL [`c:A`; `v:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`poly_ring (f:A ring) (:1)`;
      `\c. poly_sub f (poly_var f one) (poly_const f (c:A))`;
      `{c:A}`; `R:A->bool`] RING_DIVIDES_PRODUCT_SUBSET) THEN
    ASM_SIMP_TAC[SING_SUBSET; RING_PRODUCT_SING;
                 POLY_X_MINUS_A_IN_CARRIER] THEN
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:(1->num)->A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o CONJUNCT2 o CONJUNCT2) THEN
    SUBGOAL_THEN
     `ring_mul (poly_ring f (:1))
       (poly_sub f (poly_var f one) (poly_const f (c:A))) w =
      ring_mul (poly_ring f (:1)) w
       (poly_sub f (poly_var f one) (poly_const f c))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER];
      MODULE_ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER]];
    EXPAND_TAC "q" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_COPRIME_PRODUCT_DIVIDES o
      snd) THEN
    ASM_SIMP_TAC[PID_IMP_UFD; PID_POLY_RING; POLY_X_MINUS_A_IN_CARRIER;
                 pairwise; RING_COPRIME_X_MINUS_A]]);;

let MODULE_MINIMAL_POLYNOMIAL_EIGENBASIS = prove
 (`!f (M:B group#(A->B->B)) h b.
        field f /\ module f M /\ finitely_generated_module f M /\
        module_homomorphism f (M,M) h /\ module_basis f M b /\
        (!v. v IN b ==> ?c. c IN ring_carrier f /\ h v = SND M c v)
        ==> module_minimal_polynomial f M h =
            ring_product (poly_ring f (:1))
             {c | c IN ring_carrier f /\
                  ?v. v IN group_carrier(FST M) /\ ~(v = group_id(FST M)) /\
                      h v = SND M c v}
             (\c. poly_sub f (poly_var f one) (poly_const f c))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULE_MINIMAL_POLYNOMIAL_EIGENBASIS_ROOTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `c:A` THEN
  ASM_CASES_TAC `(c:A) IN ring_carrier f` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `M:B group#(A->B->B)`; `h:B->B`; `c:A`]
    ENDOMORPHISM_EIGENVALUE_DIVIDES_MINIMAL_POLYNOMIAL_EQ) THEN
  ASM_SIMP_TAC[POLY_DIVIDES_X_MINUS_ROOT_EQ;
               MODULE_MINIMAL_POLYNOMIAL_IN_CARRIER] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MONIC_IMP_NONZERO THEN
    ASM_SIMP_TAC[MODULE_MINIMAL_POLYNOMIAL; FIELD_IMP_NONTRIVIAL_RING;
                 RING_POLYNOMIAL];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Diagonalizability. For a finitely generated module M over a field, M has  *)
(* a basis of eigenvectors of h iff the minimal polynomial splits into       *)
(* distinct linear factors (it splits and is squarefree), that is, iff it is *)
(* the product of the X - c over its roots c                                 *)
(* (POLY_SPLITS_SQUAREFREE_EQ_ROOTS_PRODUCT). One way this is                *)
(* MODULE_MINIMAL_POLYNOMIAL_EIGENBASIS_ROOTS. Conversely, the X - c are     *)
(* pairwise coprime, so every vector is a sum of eigenvectors, and these,    *)
(* spanning M, contain a basis.                                              *)
(* ------------------------------------------------------------------------- *)

let ENDOMORPHISM_DIAGONALIZABLE = prove
 (`!f (M:B group#(A->B->B)) h.
        field f /\ module f M /\ finitely_generated_module f M /\
        module_homomorphism f (M,M) h
        ==> ((?b. module_basis f M b /\
                  !v. v IN b
                      ==> ?c. c IN ring_carrier f /\ h v = SND M c v) <=>
             poly_splits f (module_minimal_polynomial f M h) /\
             ring_squarefree (poly_ring f (:1))
              (module_minimal_polynomial f M h))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`f:A ring`; `G:B group`; `e:A->B->B`; `h:B->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `module_minimal_polynomial f (G:B group,(e:A->B->B)) h`]
   POLY_SPLITS_SQUAREFREE_EQ_ROOTS_PRODUCT) THEN
  ASM_SIMP_TAC[MODULE_MINIMAL_POLYNOMIAL] THEN DISCH_THEN SUBST1_TAC THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC MODULE_MINIMAL_POLYNOMIAL_EIGENBASIS_ROOTS THEN
    EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[FST; SND];
    DISCH_THEN(MP_TAC o SYM)] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`f:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`]
    MODULE_MINIMAL_POLYNOMIAL) THEN
  MP_TAC(ISPECL [`f:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`]
    MODULE_MINIMAL_POLYNOMIAL_DIVIDES) THEN
  MP_TAC(ISPECL [`f:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`]
    ENDOMORPHISM_POLY_MODULE_X_MINUS_C) THEN
  MP_TAC(ISPECL [`f:A ring`; `(G:B group,(e:A->B->B))`; `h:B->B`]
    MODULE_ENDOMORPHISM_POLY_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  ABBREV_TAC `mp = module_minimal_polynomial f (G:B group,(e:A->B->B)) h` THEN
  REWRITE_TAC[ENDOMORPHISM_POLY_MODULE; SND] THEN
  ABBREV_TAC
   `act = poly_extend (f,module_bicommutant f (G,e) h)
           (\a. RESTRICTION (group_carrier G) ((e:A->B->B) a))
           (\v:1. RESTRICTION (group_carrier G) (h:B->B))` THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "xc") THEN
  DISCH_THEN(MP_TAC o SPEC `mp:(1->num)->A`) THEN
  DISCH_THEN(fun th ->
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    MP_TAC th) THEN
  ASM_REWRITE_TAC[RING_DIVIDES_REFL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `mp:(1->num)->A`] POLY_ROOT_BOUND) THEN
  ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MONIC_IMP_NONZERO THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL; FIELD_IMP_NONTRIVIAL_RING];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `{c | c IN ring_carrier f /\ poly_eval f (mp:(1->num)->A) c = ring_0 f}
    SUBSET ring_carrier f`
  MP_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  SPEC_TAC
   (`{c | c IN ring_carrier f /\ poly_eval f (mp:(1->num)->A) c = ring_0 f}`,
    `R:A->bool`) THEN
  REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `E = {z | z IN group_carrier G /\
             ?c. c IN ring_carrier f /\ h z = (e:A->B->B) c z}` THEN
  SUBGOAL_THEN `(E:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `G:B group`; `e:A->B->B`; `E:B->bool`]
    MODULE_SPANNING_CONTAINS_BASIS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:B->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[MODULE_SPAN_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring (f:A ring) (:1)`; `G:B group`; `act:((1->num)->A)->B->B`;
    `R:A->bool`; `\c. poly_sub f (poly_var f one) (poly_const f (c:A))`]
   MODULE_COPRIME_FAMILY_EXISTS) THEN
  ASM_SIMP_TAC[PID_IMP_BEZOUT_RING; PID_POLY_RING; POLY_X_MINUS_A_IN_CARRIER;
               RING_COPRIME_X_MINUS_A] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  MATCH_MP_TAC IN_SUBGROUP_SUM THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `e:A->B->B`] THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
    ALL_TAC] THEN
  X_GEN_TAC `c:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `G:B group`; `e:A->B->B`; `E:B->bool`]
    MODULE_SPAN_SUPERSET) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  EXPAND_TAC "E" THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `c:A` THEN ASM_SIMP_TAC[] THEN
  REMOVE_THEN "xc" (MP_TAC o SPECL [`c:A`; `(y:A->B) c`]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the Jordan form. Two sums of Jordan modules over a field    *)
(* are isomorphic iff they have, for each c and k, the same number of blocks *)
(* jordan_module f c k (ISOMORPHIC_SUM_JORDAN_MODULES): equal numbers give a *)
(* bijection of the index sets that matches the blocks, and for isomorphic   *)
(* sums the elementary-divisor uniqueness theorem gives equal numbers, since *)
(* X - c and X - d are associates iff c = d. So two decompositions of one    *)
(* endomorphism as in JORDAN_FORM have the same blocks (JORDAN_FORM_UNIQUE). *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHIC_SUM_JORDAN_MODULES = prove
 (`!f m (c:num->A) k m' c' k'.
        field f /\
        (!j. 1 <= j /\ j <= m ==> c j IN ring_carrier f /\ 1 <= k j) /\
        (!j. 1 <= j /\ j <= m' ==> c' j IN ring_carrier f /\ 1 <= k' j)
        ==> (isomorphic_module (poly_ring f (:1))
              (sum_module (1..m) (\j. jordan_module f (c j) (k j)),
               sum_module (1..m') (\j. jordan_module f (c' j) (k' j))) <=>
             !d n. CARD {j | j IN 1..m /\ c j = d /\ k j = n} =
                   CARD {j | j IN 1..m' /\ c' j = d /\ k' j = n})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`1..m`; `1..m'`; `\j. (c:num->A) j,(k:num->num) j`;
                   `\j. (c':num->A) j,(k':num->num) j`]
      FINITE_FIBRES_BIJECTIONS) THEN
    REWRITE_TAC[FINITE_NUMSEG; FORALL_PAIR_THM; PAIR_EQ] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:num->num` (X_CHOOSE_TAC `h':num->num`)) THEN
    MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_BIJECTIONS THEN
    MAP_EVERY EXISTS_TAC [`h:num->num`; `h':num->num`] THEN
    ASM_SIMP_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ISOMORPHIC_MODULE_REFL]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MAP_EVERY X_GEN_TAC [`d:A`; `n:num`] THEN
  ASM_CASES_TAC `(d:A) IN ring_carrier f` THENL
   [ALL_TAC;
    MATCH_MP_TAC(MESON[]
     `!s t. s:num->bool = {} /\ t:num->bool = {} ==> CARD s = CARD t`) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; IN_NUMSEG] THEN
    ASM_SMT_TAC[]] THEN
  MP_TAC(ISPECL
   [`poly_ring (f:A ring) (:1)`; `0`; `m:num`;
    `\j. poly_sub f (poly_var f one) (poly_const f ((c:num->A) j))`;
    `k:num->num`; `0`; `m':num`;
    `\j. poly_sub f (poly_var f one) (poly_const f ((c':num->A) j))`;
    `k':num->num`] PID_ELEMENTARY_DIVISORS_UNIQUE) THEN
  ASM_SIMP_TAC[PID_POLY_RING; RING_PRIME_X_MINUS_A] THEN ANTS_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULES THEN
    ASM_REWRITE_TAC[GSYM jordan_module] THEN
    REWRITE_TAC[ISOMORPHIC_MODULE_REFL; MODULE_FREE_MODULE];
    DISCH_THEN(MP_TAC o SPECL
     [`poly_sub f (poly_var f one) (poly_const f (d:A))`; `n:num`])] THEN
  ASM_SIMP_TAC[RING_PRIME_X_MINUS_A] THEN
  MATCH_MP_TAC(MESON[]
   `!s s' t t'. s:num->bool = s' /\ t:num->bool = t'
                ==> CARD s = CARD t ==> CARD s' = CARD t'`) THEN
  CONJ_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_NUMSEG] THEN X_GEN_TAC `j:num` THEN
  MATCH_MP_TAC(TAUT
   `(p ==> (q <=> q')) ==> (p /\ q /\ r <=> p /\ q' /\ r)`) THEN
  STRIP_TAC THEN MATCH_MP_TAC RING_ASSOCIATES_X_MINUS_A THEN
  ASM_SIMP_TAC[]);;

let JORDAN_FORM_UNIQUE = prove
 (`!f (M:B group#(A->B->B)) h m c k m' c' k'.
        field f /\
        (!j. 1 <= j /\ j <= m ==> c j IN ring_carrier f /\ 1 <= k j) /\
        (!j. 1 <= j /\ j <= m' ==> c' j IN ring_carrier f /\ 1 <= k' j) /\
        isomorphic_module (poly_ring f (:1))
         (endomorphism_poly_module f M h,
          sum_module (1..m) (\j. jordan_module f (c j) (k j))) /\
        isomorphic_module (poly_ring f (:1))
         (endomorphism_poly_module f M h,
          sum_module (1..m') (\j. jordan_module f (c' j) (k' j)))
        ==> !d n. CARD {j | j IN 1..m /\ c j = d /\ k j = n} =
                  CARD {j | j IN 1..m' /\ c' j = d /\ k' j = n}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) ISOMORPHIC_SUM_JORDAN_MODULES o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `endomorphism_poly_module f (M:B group#(A->B->B)) h` THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Endomorphisms with a matrix on a basis. If P is a module over f[X], the   *)
(* f[X]-module of the multiplication by X on P, viewed over f, is P again.   *)
(* If b_1, ..., b_N span an r-module M and are independent (in coordinate    *)
(* form), the map v |-> sum_i v_i b_i is an isomorphism from r^N to M; when  *)
(* also g(b_j) = sum_i B_ij b_i, it carries v |-> B v to g, so the           *)
(* r[X]-modules of v |-> B v and of g are isomorphic. Together: a basis of P *)
(* over f in which X acts by the matrix B makes P the f[X]-module of         *)
(* v |-> B v (ISOMORPHIC_RING_MATRIX_POLY_MODULE_BASIS; f is any ring). Two  *)
(* matrices over any ring r are similar iff the modules over r[X] that they  *)
(* define are isomorphic (RING_MATRIX_SIMILAR_ENDOMORPHISM_POLY_MODULE). So  *)
(* over a nontrivial ring f, if the f[X]-module of a matrix A is isomorphic  *)
(* to P and b_1, ..., b_n is a basis of P over f, then n = N and A is        *)
(* similar to every matrix B by which X acts on that basis                   *)
(* (RING_MATRIX_SIMILAR_POLY_MODULE_BASIS).                                  *)
(* ------------------------------------------------------------------------- *)

let ENDOMORPHISM_POLY_MODULE_POLY_MODULE = prove
 (`!f (P:B group#(((1->num)->A)->B->B)).
        module (poly_ring f (:1)) P
        ==> isomorphic_module (poly_ring f (:1))
             (endomorphism_poly_module f
                (restrict_scalars (poly_const f) P) (SND P (poly_var f one)),
              P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module f
     (restrict_scalars (poly_const f) (P:B group#(((1->num)->A)->B->B))) /\
    module_homomorphism f
     (restrict_scalars (poly_const f) P,restrict_scalars (poly_const f) P)
     (SND P (poly_var f one))`
   (fun th -> STRIP_ASSUME_TAC th THEN
              ASSUME_TAC(MATCH_MP MODULE_ENDOMORPHISM_POLY_MODULE th))
  THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN;
      MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN] THEN
    EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; POLY_VAR_UNIV;
                 MODULE_HOMOMORPHISM_SCALAR_GEN];
    ALL_TAC] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_EQ_STRUCTURE THEN
  REWRITE_TAC[FST_ENDOMORPHISM_POLY_MODULE; RESTRICT_SCALARS] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN
  REWRITE_TAC[FORALL_ONE_THM; IN_UNIV] THEN
  MODULE_ASM_SIMP_TAC[ENDOMORPHISM_POLY_MODULE_CONST;
                      ENDOMORPHISM_POLY_MODULE_VAR;
                      FST_ENDOMORPHISM_POLY_MODULE; RESTRICT_SCALARS]);;

let ISOMORPHIC_ENDOMORPHISM_POLY_MODULE_RING_MATRIX = prove
 (`!r (M:B group#(A->B->B)) g (b:num->B) (B:A^N^N).
        module r M /\ module_homomorphism r (M,M) g /\ ring_matrix r B /\
        (!i. 1 <= i /\ i <= dimindex(:N) ==> b i IN group_carrier(FST M)) /\
        module_span r M (IMAGE b (1..dimindex(:N))) = group_carrier(FST M) /\
        (!v:A^N. ring_vector r v /\
                 group_sum (FST M) (1..dimindex(:N)) (\i. SND M (v$i) (b i)) =
                 group_id(FST M)
                 ==> v = ring_vector_0 r) /\
        (!j. 1 <= j /\ j <= dimindex(:N)
             ==> g(b j) =
                 group_sum (FST M) (1..dimindex(:N))
                  (\i. SND M (B$i$j) (b i)))
        ==> isomorphic_module (poly_ring r (:1))
             (endomorphism_poly_module r (ring_vector_module r)
                (ring_matrix_vector_mul r B),
              endomorphism_poly_module r M g)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `g:B->B`; `b:num->B`;
    `B:A^N^N`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `b:num->B`]
    MODULE_HOMOMORPHISM_RING_VECTOR_SUM) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_vector_module r:(A^N)group#(A->A^N->A^N)`;
                 `(G:B group,(e:A->B->B))`;
                 `ring_matrix_vector_mul r (B:A^N^N)`; `g:B->B`]
    ISOMORPHIC_ENDOMORPHISM_POLY_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_RING_VECTOR_MODULE] THEN
  DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC
   `\v:A^N. group_sum G (1..dimindex(:N)) (\i. (e:A->B->B) (v$i) (b i))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `b:num->B`]
      MODULE_ISOMORPHISM_RING_VECTOR_SUM) THEN
    ASM_REWRITE_TAC[FST; SND];
    ALL_TAC] THEN
  REWRITE_TAC[ring_vector_module; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`;
    `(\v:A^N. group_sum G (1..dimindex(:N)) (\i. (e:A->B->B) (v$i) (b i))) o
     ring_matrix_vector_mul r (B:A^N^N)`;
    `(g:B->B) o
     (\v:A^N. group_sum G (1..dimindex(:N)) (\i. (e:A->B->B) (v$i) (b i)))`]
    MODULE_HOMOMORPHISMS_EQ_FROM_RING_VECTOR_MODULE) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ring_vector_module r:(A^N)group#(A->A^N->A^N)` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(G:B group,(e:A->B->B))` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `b:num->B`;
                   `j:num`] GROUP_SUM_RING_VECTOR_BASIS) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS]]);;

let ISOMORPHIC_RING_MATRIX_POLY_MODULE_BASIS = prove
 (`!f (P:C group#(((1->num)->A)->C->C)) (b:num->C) (B:A^N^N).
        module (poly_ring f (:1)) P /\ ring_matrix f B /\
        (!i. 1 <= i /\ i <= dimindex(:N) ==> b i IN group_carrier(FST P)) /\
        module_span f (restrict_scalars (poly_const f) P)
         (IMAGE b (1..dimindex(:N))) = group_carrier(FST P) /\
        (!x. (!i. i IN 1..dimindex(:N) ==> x i IN ring_carrier f) /\
             group_sum (FST P) (1..dimindex(:N))
              (\i. SND P (poly_const f (x i)) (b i)) = group_id(FST P)
             ==> !i. i IN 1..dimindex(:N) ==> x i = ring_0 f) /\
        (!j. 1 <= j /\ j <= dimindex(:N)
             ==> SND P (poly_var f one) (b j) =
                 group_sum (FST P) (1..dimindex(:N))
                  (\i. SND P (poly_const f (B$i$j)) (b i)))
        ==> isomorphic_module (poly_ring f (:1))
             (endomorphism_poly_module f (ring_vector_module f)
                (ring_matrix_vector_mul f B),P)`,
  REPEAT STRIP_TAC THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `endomorphism_poly_module f
     (restrict_scalars (poly_const f) (P:C group#(((1->num)->A)->C->C)))
     (SND P (poly_var f one))` THEN
  ASM_SIMP_TAC[ENDOMORPHISM_POLY_MODULE_POLY_MODULE] THEN
  MATCH_MP_TAC ISOMORPHIC_ENDOMORPHISM_POLY_MODULE_RING_MATRIX THEN
  EXISTS_TAC `b:num->C` THEN ASM_REWRITE_TAC[RESTRICT_SCALARS] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN;
    MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN;
    X_GEN_TAC `v:A^N` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\i. (v:A^N)$i`) THEN
    ASM_REWRITE_TAC[IN_NUMSEG] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[ring_vector];
      SIMP_TAC[ring_vector_0; CART_EQ; LAMBDA_BETA]]] THEN
  EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; POLY_VAR_UNIV;
               MODULE_HOMOMORPHISM_SCALAR_GEN]);;

let RING_MATRIX_SIMILAR_ENDOMORPHISM_POLY_MODULE = prove
 (`!r (A:A^N^N) B.
        ring_matrix r A /\ ring_matrix r B
        ==> ((?P. P IN group_carrier(general_linear_group r) /\
                  A = ring_matrix_mul r (ring_matrix_mul r P B)
                                        (ring_matrix_inv r P)) <=>
             isomorphic_module (poly_ring r (:1))
              (endomorphism_poly_module r (ring_vector_module r)
                 (ring_matrix_vector_mul r A),
               endomorphism_poly_module r (ring_vector_module r)
                 (ring_matrix_vector_mul r B)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_SIMILAR_INTERTWINE;
               ISOMORPHIC_ENDOMORPHISM_POLY_MODULE;
               MODULE_RING_VECTOR_MODULE;
               MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL] THEN
  REWRITE_TAC[ring_vector_module; RING_VECTOR_GROUP; IN_ELIM_THM]);;

let RING_MATRIX_SIMILAR_POLY_MODULE_BASIS = prove
 (`!f (A:A^N^N) (P:C group#(((1->num)->A)->C->C)) (b:num->C) n.
        ~trivial_ring f /\ ring_matrix f A /\
        module (poly_ring f (:1)) P /\
        isomorphic_module (poly_ring f (:1))
         (endomorphism_poly_module f (ring_vector_module f)
            (ring_matrix_vector_mul f A),P) /\
        (!i. 1 <= i /\ i <= n ==> b i IN group_carrier(FST P)) /\
        module_span f (restrict_scalars (poly_const f) P) (IMAGE b (1..n)) =
        group_carrier(FST P) /\
        (!x. (!i. i IN 1..n ==> x i IN ring_carrier f) /\
             group_sum (FST P) (1..n) (\i. SND P (poly_const f (x i)) (b i)) =
             group_id(FST P)
             ==> !i. i IN 1..n ==> x i = ring_0 f)
        ==> n = dimindex(:N) /\
            !B. ring_matrix f B /\
                (!j. 1 <= j /\ j <= n
                     ==> SND P (poly_var f one) (b j) =
                         group_sum (FST P) (1..n)
                          (\i. SND P (poly_const f (B$i$j)) (b i)))
                ==> ?Q. Q IN group_carrier(general_linear_group f) /\
                        A = ring_matrix_mul f (ring_matrix_mul f Q B)
                                              (ring_matrix_inv f Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `1..n`; `1..dimindex(:N)`]
      ISOMORPHIC_FREE_MODULES_CARD_EQ) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ISOMORPHIC_MODULE_TRANS_TAC
     `restrict_scalars (poly_const f)
       (P:C group#(((1->num)->A)->C->C))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_ISOMORPHIC THEN
      EXISTS_TAC
       `\x. group_sum (FST P) (1..n)
             (\i. SND(P:C group#(((1->num)->A)->C->C))
                   (poly_const f ((x:num->A) i)) (b i))` THEN
      MP_TAC(ISPECL
       [`f:A ring`;
        `restrict_scalars (poly_const f)
          (P:C group#(((1->num)->A)->C->C))`;
        `1..n`; `b:num->C`] MODULE_ISOMORPHISM_FREE_MODULE_SUM) THEN
      REWRITE_TAC[RESTRICT_SCALARS] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_NUMSEG] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN
        EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
        ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
        ASM_MESON_TAC[IN_NUMSEG]];
      ALL_TAC] THEN
    ISOMORPHIC_MODULE_TRANS_TAC
     `restrict_scalars (poly_const f)
       (endomorphism_poly_module f (ring_vector_module f)
         (ring_matrix_vector_mul f (A:A^N^N)))` THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
      MATCH_MP_TAC ISOMORPHIC_MODULE_RESTRICT_SCALARS THEN
      EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
      ALL_TAC] THEN
    ISOMORPHIC_MODULE_TRANS_TAC
     `ring_vector_module f:(A^N)group#(A->A^N->A^N)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISOMORPHIC_MODULE_EQ_STRUCTURE THEN
      REWRITE_TAC[RESTRICT_SCALARS; FST_ENDOMORPHISM_POLY_MODULE] THEN
      ASM_SIMP_TAC[ENDOMORPHISM_POLY_MODULE_CONST; MODULE_RING_VECTOR_MODULE;
                   MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL];
      ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
      MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_ISOMORPHIC THEN
      EXISTS_TAC `\x:num->A. (lambda i. x i):A^N` THEN
      REWRITE_TAC[MODULE_ISOMORPHISM_FREE_MODULE_RING_VECTOR]];
    DISCH_THEN SUBST_ALL_TAC THEN X_GEN_TAC `B:A^N^N` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_SIMILAR_ENDOMORPHISM_POLY_MODULE] THEN
    ISOMORPHIC_MODULE_TRANS_TAC `P:C group#(((1->num)->A)->C->C)` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
    MATCH_MP_TAC ISOMORPHIC_RING_MATRIX_POLY_MODULE_BASIS THEN
    EXISTS_TAC `b:num->C` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Block diagonal matrices and the Jordan matrix. When blocks of sizes k(1), *)
(* k(2), ... are laid along the positions 1, 2, ..., the position i lies in  *)
(* the block ring_matrix_block_index k i, the j with                         *)
(* nsum(1..j-1) k < i <= nsum(1..j) k (RING_MATRIX_BLOCK_INDEX, for          *)
(* 1 <= i <= nsum(1..m) k). For i >= 1 it is minimal j. i <= nsum(1..j) k    *)
(* (RING_MATRIX_BLOCK_INDEX_MINIMAL), the least such j if there is one, and  *)
(* nsum(1..j-1) k < i holds for it also when i lies beyond all the blocks    *)
(* (RING_MATRIX_BLOCK_INDEX_BELOW). ring_matrix_block_diagonal r k B has the *)
(* blocks B 1, B 2, ... of sizes k(1), k(2), ... down the diagonal and 0     *)
(* elsewhere, the entry (i,j) of B l being B l i j. ring_matrix_jordan r c k *)
(* is the block diagonal matrix whose j-th block has c(j) on its diagonal    *)
(* and 1 just above it (RING_MATRIX_JORDAN_BLOCK_DIAGONAL). It is upper      *)
(* triangular, so its characteristic polynomial is the product of the X - c  *)
(* over its diagonal (RING_MATRIX_CHARPOLY_JORDAN), which splits when the    *)
(* c(j) lie in r (POLY_SPLITS_RING_MATRIX_CHARPOLY_JORDAN).                  *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_block_index = new_definition
 `ring_matrix_block_index (k:num->num) i =
        @j. 1 <= j /\ nsum(1..j-1) k < i /\ i <= nsum(1..j) k`;;

let ring_matrix_block_diagonal = new_definition
 `(ring_matrix_block_diagonal (r:A ring) k (B:num->num->num->A)):A^N^N =
        lambda i j. if ring_matrix_block_index k i =
                       ring_matrix_block_index k j
                    then B (ring_matrix_block_index k i)
                           (i - nsum(1..ring_matrix_block_index k i - 1) k)
                           (j - nsum(1..ring_matrix_block_index k i - 1) k)
                    else ring_0 r`;;

let ring_matrix_jordan = new_definition
 `(ring_matrix_jordan (r:A ring) (c:num->A) (k:num->num)):A^N^N =
        lambda i j. if j = i then c(ring_matrix_block_index k i)
                    else if j = i + 1 /\
                            ring_matrix_block_index k j =
                            ring_matrix_block_index k i
                         then ring_1 r else ring_0 r`;;

let RING_MATRIX_BLOCK_INDEX_UNIQUE = prove
 (`!k i j. 1 <= j /\ nsum(1..j-1) k < i /\ i <= nsum(1..j) k
           ==> ring_matrix_block_index k i = j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_matrix_block_index] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `j':num` THEN BETA_TAC THEN
  EQ_TAC THENL [STRIP_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`k:num->num`; `j:num`; `j' - 1`] NSUM_NUMSEG_MONO);
    MP_TAC(SPECL [`k:num->num`; `j':num`; `j - 1`] NSUM_NUMSEG_MONO)] THEN
  ASM_ARITH_TAC);;

let RING_MATRIX_BLOCK_INDEX_MINIMAL = prove
 (`!k i. 1 <= i
         ==> ring_matrix_block_index k i = minimal j. i <= nsum(1..j) k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_matrix_block_index; minimal] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[NOT_LE] THEN ASM_CASES_TAC `j = 0` THENL
   [ASM_REWRITE_TAC[ARITH; NUMSEG_CLAUSES; NSUM_CLAUSES] THEN ASM_ARITH_TAC;
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `nsum(1..j-1) k` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NSUM_NUMSEG_MONO THEN
      ASM_ARITH_TAC;
      CONJ_TAC THENL [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC] THEN
      ASM_ARITH_TAC]]);;

let RING_MATRIX_BLOCK_INDEX_BELOW = prove
 (`!k i. 1 <= i ==> nsum(1..ring_matrix_block_index k i - 1) k < i`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_BLOCK_INDEX_MINIMAL] THEN
  REWRITE_TAC[GSYM NOT_LE] THEN
  ASM_CASES_TAC `?j. i <= nsum(1..j) k` THENL
   [ALL_TAC; ASM_MESON_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MINIMAL]) THEN
  SPEC_TAC(`minimal j. i <= nsum(1..j) k`,`l:num`) THEN
  INDUCT_TAC THEN SIMP_TAC[SUC_SUB1; LT] THEN
  REWRITE_TAC[NSUM_CLAUSES_NUMSEG; ARITH_EQ] THEN ASM_ARITH_TAC);;

let RING_MATRIX_BLOCK_INDEX = prove
 (`!k m i.
        1 <= i /\ i <= nsum(1..m) k
        ==> 1 <= ring_matrix_block_index k i /\
            ring_matrix_block_index k i <= m /\
            nsum(1..ring_matrix_block_index k i - 1) k < i /\
            i <= nsum(1..ring_matrix_block_index k i) k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_BLOCK_INDEX_BELOW] THEN
  ASM_SIMP_TAC[RING_MATRIX_BLOCK_INDEX_MINIMAL] THEN
  MP_TAC(ISPEC `\j. i <= nsum(1..j) k` MINIMAL) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`minimal j. i <= nsum(1..j) k`,`l:num`) THEN GEN_TAC THEN
  ASM_CASES_TAC `l = 0` THENL
   [ASM_REWRITE_TAC[NSUM_CLAUSES_NUMSEG; ARITH_EQ] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[LE_1] THEN ASM_MESON_TAC[NOT_LT]]);;

let RING_MATRIX_JORDAN_BLOCK_DIAGONAL = prove
 (`!r c k. (ring_matrix_jordan r c k:A^N^N) =
           ring_matrix_block_diagonal r k
            (\l i j. if j = i then c l
                     else if j = i + 1 then ring_1 r else ring_0 r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix_jordan; ring_matrix_block_diagonal; CART_EQ] THEN
  SIMP_TAC[LAMBDA_BETA] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->num`; `i:num`] RING_MATRIX_BLOCK_INDEX_BELOW) THEN
  MP_TAC(SPECL [`k:num->num`; `j:num`] RING_MATRIX_BLOCK_INDEX_BELOW) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ring_matrix_block_index k j = ring_matrix_block_index k i`
  THENL
   [POP_ASSUM(fun th -> REWRITE_TAC[th]) THEN
    SPEC_TAC(`nsum(1..ring_matrix_block_index k i - 1) k`,`n:num`) THEN
    GEN_TAC THEN REWRITE_TAC[LT_EXISTS; IMP_CONJ] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:num` SUBST1_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num` SUBST1_TAC) THEN
    REWRITE_TAC[ADD_SUB2; GSYM ADD_ASSOC; EQ_ADD_LCANCEL];
    ASM_CASES_TAC `j:num = i` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[]]);;

let RING_MATRIX_JORDAN = prove
 (`!(f:A ring) c k m.
        (!j. 1 <= j /\ j <= m ==> c j IN ring_carrier f) /\
        nsum(1..m) k = dimindex(:N)
        ==> ring_matrix f (ring_matrix_jordan f c k:A^N^N)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_matrix_jordan; LAMBDA_BETA] THEN
  MP_TAC(SPECL [`k:num->num`; `m:num`; `i:num`] RING_MATRIX_BLOCK_INDEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; RING_1]));;

let RING_MATRIX_CHARPOLY_JORDAN = prove
 (`!(f:A ring) c k.
        ring_matrix_charpoly f (ring_matrix_jordan f c k:A^N^N) =
        ring_product (poly_ring f (:1)) (1..dimindex(:N))
         (\i. poly_sub f (poly_var f one)
                (poly_const f (c(ring_matrix_block_index k i))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix_charpoly; ring_charpoly] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_UPPERTRIANGULAR o
    lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ring_matrix_jordan; LAMBDA_BETA; ARITH_RULE
     `j < i ==> ~(i = j) /\ ~(j = i) /\ ~(j = i + 1)`] THEN
    REWRITE_TAC[POLY_CONST_0; CONJUNCT2 POLY_RING_CLAUSES] THEN
    MESON_TAC[RING_SUB_REFL; RING_0; POLY_RING_CLAUSES];
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
    SIMP_TAC[IN_NUMSEG; ring_matrix_jordan; LAMBDA_BETA]]);;

let POLY_SPLITS_RING_MATRIX_CHARPOLY_JORDAN = prove
 (`!(f:A ring) c k m.
        (!j. 1 <= j /\ j <= m ==> c j IN ring_carrier f) /\
        nsum(1..m) k = dimindex(:N)
        ==> poly_splits f
             (ring_matrix_charpoly f (ring_matrix_jordan f c k:A^N^N))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_MATRIX_CHARPOLY_JORDAN] THEN
  MATCH_MP_TAC POLY_SPLITS_PRODUCT THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC POLY_SPLITS_X_MINUS_A THEN
  MP_TAC(SPECL [`k:num->num`; `m:num`; `i:num`] RING_MATRIX_BLOCK_INDEX) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Bases of a finite sum of modules. Given families w l t, t < k(l), in the  *)
(* summands P l of a sum of modules over r indexed by 1..m,                  *)
(* block_basis_vector lists them block by block, the l-th block of size k(l) *)
(* occupying the positions after nsum(1..l-1) k. If each family has only the *)
(* trivial relation, so do the listed vectors                                *)
(* (BLOCK_BASIS_VECTOR_INDEPENDENT); if each spans its summand, they span    *)
(* the sum (BLOCK_BASIS_VECTOR_SPAN). The listed vectors do not change when  *)
(* the scalars of the summands are restricted                                *)
(* (BLOCK_BASIS_VECTOR_RESTRICT_SCALARS), so both statements also hold for   *)
(* the scalars restricted along a ring homomorphism                          *)
(* (BLOCK_BASIS_VECTOR_INDEPENDENT_RESTRICT_SCALARS,                         *)
(* BLOCK_BASIS_VECTOR_SPAN_RESTRICT_SCALARS). If a scalar a acts on the      *)
(* family of each summand by a matrix, a (w l u) being the sum over t < k(l) *)
(* of C l (t+1) (u+1) (w l t), then it acts on the listed vectors by the     *)
(* block diagonal matrix with the blocks C 1, C 2, ...                       *)
(* (BLOCK_BASIS_VECTOR_MATRIX).                                              *)
(* ------------------------------------------------------------------------- *)

let block_basis_vector = new_definition
 `block_basis_vector (P:num->B group#(A->B->B)) k (w:num->num->B) m i =
        RESTRICTION (1..m)
         (\l. if l = ring_matrix_block_index k i
              then w (ring_matrix_block_index k i)
                     (i - nsum(1..ring_matrix_block_index k i - 1) k - 1)
              else group_id(FST(P l)))`;;

let BLOCK_BASIS_VECTOR_IN_CARRIER = prove
 (`!(P:num->B group#(A->B->B)) k (w:num->num->B) m i.
        (!l t. 1 <= l /\ l <= m /\ t < k l
               ==> w l t IN group_carrier(FST(P l))) /\
        1 <= i /\ i <= nsum(1..m) k
        ==> block_basis_vector P k w m i IN
            group_carrier(FST(sum_module (1..m) P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->num`; `m:num`; `i:num`] RING_MATRIX_BLOCK_INDEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[block_basis_vector; sum_module; GROUP_SUM_INJECTION] THEN
  DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:num->num`; `ring_matrix_block_index k i`]
    NSUM_NUMSEG_LAST) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let BLOCK_BASIS_VECTOR_INDEPENDENT = prove
 (`!r (P:num->B group#(A->B->B)) k (w:num->num->B) m x.
        (!l. 1 <= l /\ l <= m ==> module r (P l)) /\
        (!l t. 1 <= l /\ l <= m /\ t < k l
               ==> w l t IN group_carrier(FST(P l))) /\
        (!l y. 1 <= l /\ l <= m /\ (!t. t < k l ==> y t IN ring_carrier r) /\
               group_sum (FST(P l)) {t | t < k l}
                (\t. SND(P l) (y t) (w l t)) =
               group_id(FST(P l))
               ==> !t. t < k l ==> y t = ring_0 r) /\
        (!i. i IN 1..nsum(1..m) k ==> x i IN ring_carrier r) /\
        group_sum (FST(sum_module (1..m) P)) (1..nsum(1..m) k)
         (\i. SND(sum_module (1..m) P) (x i)
               (block_basis_vector P k w m i)) =
        group_id(FST(sum_module (1..m) P))
        ==> !i. i IN 1..nsum(1..m) k ==> x i = ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "sum" o check (is_eq o concl)) THEN
  FIRST_X_ASSUM(LABEL_TAC "ind" o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `ring_0(r:A ring)`)) (concl th))) THEN
  REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->num`; `m:num`; `i:num`]
    RING_MATRIX_BLOCK_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `j = ring_matrix_block_index k i` THEN STRIP_TAC THEN
  SUBGOAL_THEN `nsum(1..j-1) k + k j = nsum(1..j) k /\
                nsum(1..j) k <= nsum(1..m) k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSUM_NUMSEG_LAST; NSUM_NUMSEG_MONO]; ALL_TAC] THEN
  REMOVE_THEN "ind" (MP_TAC o SPECL
   [`j:num`; `\t. (x:num->A) (nsum(1..j-1) k + 1 + t)`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC;
      ALL_TAC];
    DISCH_THEN(MP_TAC o SPEC `i - nsum(1..j-1) k - 1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN ASM_ARITH_TAC] THEN
  SUBGOAL_THEN
   `module (r:A ring) (FST((P:num->B group#(A->B->B)) j),SND(P j))`
  ASSUME_TAC THENL [ASM_SMT_TAC[PAIR]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `1..m`; `P:num->B group#(A->B->B)`]
    MODULE_SUM_MODULE) THEN
  ASM_REWRITE_TAC[IN_NUMSEG] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP (MESON[PAIR]
   `module r (M:B group#(A->B->B)) ==> module r (FST M,SND M)`)) THEN
  USE_THEN "sum" (MP_TAC o C AP_THM `j:num`) THEN
  REWRITE_TAC[sum_module] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_SUM_GROUP_COMPONENT o
    lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP; PAIR]; ALL_TAC] THEN
    X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP MODULE_SMUL o
      REWRITE_RULE[sum_module]) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(x:num->A) u`;
      `block_basis_vector (P:num->B group#(A->B->B)) k
                          (w:num->num->B) m u`]) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_SIMP_TAC[IN_NUMSEG] THEN
    MP_TAC(ISPECL [`P:num->B group#(A->B->B)`; `k:num->num`;
                   `w:num->num->B`; `m:num`; `u:num`]
      BLOCK_BASIS_VECTOR_IN_CARRIER) THEN
    ASM_SIMP_TAC[sum_module];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[SUM_GROUP_CLAUSES; RESTRICTION; IN_NUMSEG] THEN
  REWRITE_TAC[block_basis_vector; RESTRICTION; IN_NUMSEG] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[] `(a:B) = b ==> a = c ==> b = c`) THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST((P:num->B group#(A->B->B)) j))
     (IMAGE (\t. nsum(1..j-1) k + 1 + t) {t | t < k j})
     (\u. SND(P j) ((x:num->A) u)
           (if j = ring_matrix_block_index k u
            then (w:num->num->B) (ring_matrix_block_index k u)
                   (u - nsum(1..ring_matrix_block_index k u - 1) k - 1)
            else group_id(FST(P j))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_NUMSEG] THEN
      X_GEN_TAC `t:num` THEN DISCH_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `u:num` THEN REWRITE_TAC[IN_NUMSEG; IN_IMAGE; IN_ELIM_THM] THEN
    STRIP_TAC THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SYM) THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      MP_TAC(SPECL [`k:num->num`; `m:num`; `u:num`]
        RING_MATRIX_BLOCK_INDEX) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      EXISTS_TAC `u - nsum(1..j-1) k - 1` THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST((P:num->B group#(A->B->B)) j)`;
                   `SND((P:num->B group#(A->B->B)) j)`]
      MODULE_SMUL_ID) THEN
    ASM_SIMP_TAC[IN_NUMSEG];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `t:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_matrix_block_index k (nsum(1..j-1) k + 1 + t) = j`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_BLOCK_INDEX_UNIQUE THEN ASM_ARITH_TAC;
    REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC]);;

let BLOCK_BASIS_VECTOR_SPAN = prove
 (`!r (P:num->B group#(A->B->B)) k (w:num->num->B) m.
        (!l. 1 <= l /\ l <= m ==> module r (P l)) /\
        (!l t. 1 <= l /\ l <= m /\ t < k l
               ==> w l t IN group_carrier(FST(P l))) /\
        (!l. 1 <= l /\ l <= m
             ==> module_span r (P l) (IMAGE (w l) {t | t < k l}) =
                 group_carrier(FST(P l)))
        ==> module_span r (sum_module (1..m) P)
             (IMAGE (block_basis_vector P k w m) (1..nsum(1..m) k)) =
            group_carrier(FST(sum_module (1..m) P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `1..m`; `P:num->B group#(A->B->B)`]
    MODULE_SUM_MODULE) THEN
  ASM_REWRITE_TAC[IN_NUMSEG] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP (MESON[PAIR]
   `module r (M:B group#(A->B->B)) ==> module r (FST M,SND M)`)) THEN
  SUBGOAL_THEN
   `sum_group (1..m) (\i. FST((P:num->B group#(A->B->B)) i)) =
    FST(sum_module (1..m) P)`
  ASSUME_TAC THENL [REWRITE_TAC[sum_module]; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
  ABBREV_TAC `G = FST(sum_module (1..m) (P:num->B group#(A->B->B)))` THEN
  ABBREV_TAC `e = SND(sum_module (1..m) (P:num->B group#(A->B->B)))` THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[MODULE_SPAN_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:num->B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`1..m`; `\i. FST((P:num->B group#(A->B->B)) i)`; `y:num->B`]
   GROUP_SUM_SUM_GROUP_INJECTIONS) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP; PAIR]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC IN_SUBGROUP_SUM THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->(num->B)->num->B`] THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r
     ((FST((P:num->B group#(A->B->B)) j),SND(P j)),
      (G:(num->B)group,(e:A->(num->B)->num->B)))
     (\x. RESTRICTION (1..m)
          (\l. if l = j then x else group_id(FST(P l))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `1..m`; `P:num->B group#(A->B->B)`; `j:num`]
      MODULE_HOMOMORPHISM_SUM_INJECTION) THEN
    ASM_REWRITE_TAC[IN_NUMSEG] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MAP_EVERY EXPAND_TAC ["G"; "e"] THEN REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST((P:num->B group#(A->B->B)) j)`;
    `SND((P:num->B group#(A->B->B)) j)`;
    `G:(num->B)group`; `e:A->(num->B)->num->B`;
    `\x. RESTRICTION (1..m)
          (\l. if l = j then x
               else group_id(FST((P:num->B group#(A->B->B)) l)))`;
    `IMAGE ((w:num->num->B) j) {t | t < k j}`]
    MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `!s t x:num->B. x IN s /\ s SUBSET t ==> x IN t`) THEN
  EXISTS_TAC
   `module_span r (G:(num->B)group,(e:A->(num->B)->num->B))
     (IMAGE (\x. RESTRICTION (1..m)
          (\l. if l = j then x
               else group_id(FST((P:num->B group#(A->B->B)) l))))
        (IMAGE ((w:num->num->B) j) {t | t < k j}))` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (term_match [] `IMAGE (f:X->Y) s`) (lhs(concl th)))) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(y:num->B) j` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `(y:num->B) IN group_carrier G` THEN
    EXPAND_TAC "G" THEN REWRITE_TAC[sum_module] THEN
    SIMP_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
             IN_NUMSEG] THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC MODULE_SPAN_MONO THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG] THEN
    X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    EXISTS_TAC `nsum(1..j-1) k + 1 + t` THEN
    SUBGOAL_THEN `nsum(1..j-1) k + k j = nsum(1..j) k /\
                  nsum(1..j) k <= nsum(1..m) k`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NSUM_NUMSEG_LAST; NSUM_NUMSEG_MONO]; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    SUBGOAL_THEN `ring_matrix_block_index k (nsum(1..j-1) k + 1 + t) = j`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_BLOCK_INDEX_UNIQUE THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[block_basis_vector] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `l:num` THEN
    DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN ARITH_TAC]);;

let BLOCK_BASIS_VECTOR_RESTRICT_SCALARS = prove
 (`!(h:A->C) (P:num->B group#(C->B->B)) k (w:num->num->B) m.
        block_basis_vector (\l. restrict_scalars h (P l)) k w m =
        block_basis_vector P k w m`,
  REWRITE_TAC[FUN_EQ_THM; block_basis_vector; RESTRICT_SCALARS]);;

let BLOCK_BASIS_VECTOR_INDEPENDENT_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) (P:num->B group#(C->B->B)) k (w:num->num->B) m.
        ring_homomorphism (r,s) h /\
        (!l. 1 <= l /\ l <= m ==> module s (P l)) /\
        (!l t. 1 <= l /\ l <= m /\ t < k l
               ==> w l t IN group_carrier(FST(P l))) /\
        (!l y. 1 <= l /\ l <= m /\
               (!t. t < k l ==> y t IN ring_carrier r) /\
               group_sum (FST(P l)) {t | t < k l}
                (\t. SND(P l) (h (y t)) (w l t)) =
               group_id(FST(P l))
               ==> !t. t < k l ==> y t = ring_0 r)
        ==> !x. (!i. i IN 1..nsum(1..m) k ==> x i IN ring_carrier r) /\
                group_sum (FST(sum_module (1..m) P)) (1..nsum(1..m) k)
                 (\i. SND(sum_module (1..m) P) (h (x i))
                       (block_basis_vector P k w m i)) =
                group_id(FST(sum_module (1..m) P))
                ==> !i. i IN 1..nsum(1..m) k ==> x i = ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:num->A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\l. restrict_scalars (h:A->C) ((P:num->B group#(C->B->B)) l)`;
    `k:num->num`; `w:num->num->B`; `m:num`; `x:num->A`]
   BLOCK_BASIS_VECTOR_INDEPENDENT) THEN
  REWRITE_TAC[GSYM RESTRICT_SCALARS_SUM_MODULE; ETA_AX; RESTRICT_SCALARS;
              BLOCK_BASIS_VECTOR_RESTRICT_SCALARS] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN
  ASM_MESON_TAC[]);;

let BLOCK_BASIS_VECTOR_SPAN_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) (P:num->B group#(C->B->B)) k (w:num->num->B) m.
        ring_homomorphism (r,s) h /\
        (!l. 1 <= l /\ l <= m ==> module s (P l)) /\
        (!l t. 1 <= l /\ l <= m /\ t < k l
               ==> w l t IN group_carrier(FST(P l))) /\
        (!l. 1 <= l /\ l <= m
             ==> module_span r (restrict_scalars h (P l))
                  (IMAGE (w l) {t | t < k l}) =
                 group_carrier(FST(P l)))
        ==> module_span r (restrict_scalars h (sum_module (1..m) P))
             (IMAGE (block_basis_vector P k w m) (1..nsum(1..m) k)) =
            group_carrier(FST(sum_module (1..m) P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\l. restrict_scalars (h:A->C) ((P:num->B group#(C->B->B)) l)`;
    `k:num->num`; `w:num->num->B`; `m:num`] BLOCK_BASIS_VECTOR_SPAN) THEN
  REWRITE_TAC[GSYM RESTRICT_SCALARS_SUM_MODULE; ETA_AX; RESTRICT_SCALARS;
              BLOCK_BASIS_VECTOR_RESTRICT_SCALARS] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN
  ASM_MESON_TAC[]);;

let BLOCK_BASIS_VECTOR_MATRIX = prove
 (`!r (P:num->B group#(A->B->B)) k (w:num->num->B) m a (C:num->num->num->A).
        (!l. 1 <= l /\ l <= m ==> module r (P l)) /\ a IN ring_carrier r /\
        (!l t. 1 <= l /\ l <= m /\ t < k l
               ==> w l t IN group_carrier(FST(P l))) /\
        (!l t u. 1 <= l /\ l <= m /\ t < k l /\ u < k l
                 ==> C l (t + 1) (u + 1) IN ring_carrier r) /\
        (!l u. 1 <= l /\ l <= m /\ u < k l
               ==> SND(P l) a (w l u) =
                   group_sum (FST(P l)) {t | t < k l}
                    (\t. SND(P l) (C l (t + 1) (u + 1)) (w l t)))
        ==> !j. 1 <= j /\ j <= nsum(1..m) k
                ==> SND(sum_module (1..m) P) a
                     (block_basis_vector P k w m j) =
                    group_sum (FST(sum_module (1..m) P)) (1..nsum(1..m) k)
                     (\i. SND(sum_module (1..m) P)
                           (if ring_matrix_block_index k i =
                               ring_matrix_block_index k j
                            then C (ring_matrix_block_index k i)
                                  (i - nsum(1..ring_matrix_block_index k i - 1)
                                            k)
                                  (j - nsum(1..ring_matrix_block_index k i - 1)
                                            k)
                            else ring_0 r)
                           (block_basis_vector P k w m i))`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "act") THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->num`; `m:num`; `j:num`] RING_MATRIX_BLOCK_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l = ring_matrix_block_index k j` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nsum(1..l-1) k + k l = nsum(1..l) k /\ nsum(1..l) k <= nsum(1..m) k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSUM_NUMSEG_LAST; NSUM_NUMSEG_MONO]; ALL_TAC] THEN
  ABBREV_TAC `n0 = nsum(1..l-1) k` THEN
  SUBGOAL_THEN `?u. u < (k:num->num) l /\ j = n0 + 1 + u`
   (X_CHOOSE_THEN `u:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
  THENL [EXISTS_TAC `j - n0 - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `1..m`; `P:num->B group#(A->B->B)`; `l:num`]
    MODULE_HOMOMORPHISM_SUM_INJECTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `1..m`; `P:num->B group#(A->B->B)`]
    MODULE_SUM_MODULE) THEN
  ASM_REWRITE_TAC[IN_NUMSEG] THEN
  ABBREV_TAC
   `inj = \x:B. RESTRICTION (1..m)
            (\i. if i = l then x
                 else group_id(FST((P:num->B group#(A->B->B)) i)))` THEN
  DISCH_TAC THEN REWRITE_TAC[module_homomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")) THEN
  SUBGOAL_THEN `module r ((P:num->B group#(A->B->B)) l)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `abelian_group(FST((P:num->B group#(A->B->B)) l)) /\
    abelian_group(FST(sum_module (1..m) P))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP; PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t < k l
        ==> block_basis_vector (P:num->B group#(A->B->B)) k w m (n0 + 1 + t) =
            inj((w:num->num->B) l t) /\
            ring_matrix_block_index k (n0 + 1 + t) = l`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_BLOCK_INDEX_UNIQUE THEN ASM_ARITH_TAC;
      DISCH_TAC THEN EXPAND_TAC "inj" THEN
      ASM_REWRITE_TAC[block_basis_vector;
                      ARITH_RULE `(n + 1 + t) - n - 1 = t`]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REMOVE_THEN "act" (MP_TAC o SPECL [`l:num`; `u:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "act") THEN
  USE_THEN "inj" (MP_TAC o SPECL [`a:A`; `(w:num->num->B) l u`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REMOVE_THEN "act" SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`FST((P:num->B group#(A->B->B)) l)`;
    `FST(sum_module (1..m) (P:num->B group#(A->B->B)))`; `inj:B->num->B`;
    `{t:num | t < (k:num->num) l}`;
    `\t. SND((P:num->B group#(A->B->B)) l)
           ((C:num->num->num->A) l (t + 1) (u + 1)) ((w:num->num->B) l t)`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_GEN) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`FST(sum_module (1..m) (P:num->B group#(A->B->B)))`; `1..nsum(1..m) k`;
    `IMAGE (\t. n0 + 1 + t) {t | t < (k:num->num) l}`]
   GROUP_SUM_SUPERSET) THEN
  DISCH_THEN(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) th o rand o snd)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_NUMSEG] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    ASM_CASES_TAC `ring_matrix_block_index k i = l` THENL
     [MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN EXISTS_TAC `i - n0 - 1` THEN
      MP_TAC(SPECL [`k:num->num`; `m:num`; `i:num`]
        RING_MATRIX_BLOCK_INDEX) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      DISCH_THEN(K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_0_SMUL_GEN) THEN
      MATCH_MP_TAC BLOCK_BASIS_VECTOR_IN_CARRIER THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `t:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `(n + 1 + t) - n = t + 1`]);;

(* ------------------------------------------------------------------------- *)
(* The Jordan bases of the summands, listed block by block: each block is    *)
(* listed backwards, so that X acts by c on the diagonal and 1 just above it *)
(* (JORDAN_BASIS_VECTOR_SHIFT; JORDAN_BASIS_VECTOR_MATRIX, from              *)
(* JORDAN_VECTOR_MATRIX and BLOCK_BASIS_VECTOR_MATRIX). The listed vectors   *)
(* have only the trivial relation and span the sum of the Jordan modules     *)
(* over f, for any ring f: so the f[X]-module of a Jordan matrix is the sum  *)
(* of the Jordan modules of its blocks (RING_MATRIX_JORDAN_POLY_MODULE).     *)
(* Over a nontrivial ring a matrix whose f[X]-module is a sum of Jordan      *)
(* modules is similar to the Jordan matrix with these blocks, whose sizes    *)
(* add up to N (RING_MATRIX_SIMILAR_SUM_JORDAN_MODULES). So over a field the *)
(* f[X]-module of a matrix is a sum of Jordan modules iff its characteristic *)
(* polynomial splits (RING_MATRIX_JORDAN_FORM: the minimal polynomial        *)
(* divides it, and the characteristic polynomial of a Jordan matrix splits), *)
(* and a matrix is similar to a Jordan matrix iff its characteristic         *)
(* polynomial splits (RING_MATRIX_SIMILAR_JORDAN_MATRIX).                    *)
(* ------------------------------------------------------------------------- *)

(* The Jordan vectors of one module have only the trivial relation: the      *)
(* coordinate form of their independence, which also holds over the trivial  *)
(* ring.                                                                     *)
let JORDAN_VECTOR_COORDINATES = prove
 (`!(f:A ring) c k y.
        c IN ring_carrier f /\
        (!t. t < k ==> y t IN ring_carrier f) /\
        group_sum (FST(jordan_module f c k)) {t | t < k}
         (\t. SND(jordan_module f c k) (poly_const f (y t))
                (jordan_vector f c k t)) =
        group_id(FST(jordan_module f c k))
        ==> !t. t < k ==> y t = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `k = 0` THENL [ASM_REWRITE_TAC[LT]; ALL_TAC] THEN
  ASM_CASES_TAC `trivial_ring(f:A ring)` THENL
   [ASM_MESON_TAC[trivial_ring; IN_SING]; ALL_TAC] THEN
  MP_TAC(SPECL [`f:A ring`; `c:A`; `k:num`] JORDAN_MODULE_BASIS) THEN
  ASM_SIMP_TAC[LE_1] THEN
  ABBREV_TAC `v = jordan_vector (f:A ring) c k` THEN
  REWRITE_TAC[restrict_scalars; module_basis; module_independent] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!s t. s < k /\ t < k /\ (v:num->((1->num)->A)->bool) s = v t ==> s = t`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`v:num->((1->num)->A)->bool`; `{t:num | t < k}`]
      CARD_IMAGE_EQ_INJ) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN
    ASM_REWRITE_TAC[CARD_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t < k
        ==> (@s. s < k /\ (v:num->((1->num)->A)->bool) s = v t) = t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`IMAGE (v:num->((1->num)->A)->bool) {t | t < k}`;
    `\w. (y:num->A) (@s. s < k /\ (v:num->((1->num)->A)->bool) s = w)`]) THEN
  REWRITE_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; SUBSET_REFL; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    MP_TAC(SPECL [`f:A ring`; `c:A`; `k:num`] JORDAN_MODULE_CLAUSES) THEN
    ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP; PAIR];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
    check (fun th ->
    is_eq(concl th) && is_comb(lhand(concl th)) &&
    can (find_term ((=) `group_sum:(((1->num)->A)->bool)group->(num->bool)->
                    (num->((1->num)->A)->bool)->((1->num)->A)->bool`))
        (concl th))) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM; o_THM]);;

let jordan_basis_vector = new_definition
 `jordan_basis_vector (f:A ring) c k m i =
        RESTRICTION (1..m)
         (\l. if l = ring_matrix_block_index k i
              then jordan_vector f (c(ring_matrix_block_index k i))
                     (k(ring_matrix_block_index k i))
                     (nsum(1..ring_matrix_block_index k i) k - i)
              else group_id(FST(jordan_module f (c l) (k l))))`;;

let JORDAN_BASIS_VECTOR_IN_CARRIER = prove
 (`!(f:A ring) c k m i.
        (!j. 1 <= j /\ j <= m ==> c j IN ring_carrier f) /\
        1 <= i /\ i <= nsum(1..m) k
        ==> jordan_basis_vector f c k m i IN
            group_carrier
             (FST(sum_module (1..m) (\j. jordan_module f (c j) (k j))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->num`; `m:num`; `i:num`] RING_MATRIX_BLOCK_INDEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[jordan_basis_vector; sum_module] THEN
  REWRITE_TAC[GROUP_SUM_INJECTION] THEN
  ASM_SIMP_TAC[JORDAN_VECTOR_IN_CARRIER]);;

let JORDAN_BASIS_VECTOR_BLOCK_BASIS_VECTOR = prove
 (`!(f:A ring) c k m i.
        1 <= i /\ i <= nsum(1..m) k
        ==> jordan_basis_vector f c k m i =
            block_basis_vector (\j. jordan_module f (c j) (k j)) k
              (\j t. jordan_vector f (c j) (k j) (k j - 1 - t)) m i`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[jordan_basis_vector; block_basis_vector] THEN
  MP_TAC(SPECL [`k:num->num`; `m:num`; `i:num`] RING_MATRIX_BLOCK_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `j = ring_matrix_block_index k i` THEN STRIP_TAC THEN
  SUBGOAL_THEN `nsum(1..j-1) k + k j = nsum(1..j) k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSUM_NUMSEG_LAST]; ALL_TAC] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let JORDAN_BASIS_VECTOR_INDEPENDENT = prove
 (`!(f:A ring) c k m x.
        (!j. 1 <= j /\ j <= m ==> c j IN ring_carrier f /\ 1 <= k j) /\
        (!i. i IN 1..nsum(1..m) k ==> x i IN ring_carrier f) /\
        group_sum (FST(sum_module (1..m) (\j. jordan_module f (c j) (k j))))
         (1..nsum(1..m) k)
         (\i. SND(sum_module (1..m) (\j. jordan_module f (c j) (k j)))
               (poly_const f (x i)) (jordan_basis_vector f c k m i)) =
        group_id(FST(sum_module (1..m) (\j. jordan_module f (c j) (k j))))
        ==> !i. i IN 1..nsum(1..m) k ==> x i = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "sum" o check (is_eq o concl)) THEN
  MP_TAC(ISPECL
   [`f:A ring`;
    `\j. restrict_scalars (poly_const (f:A ring))
           (jordan_module f ((c:num->A) j) ((k:num->num) j))`;
    `k:num->num`;
    `\j t. jordan_vector (f:A ring) ((c:num->A) j) ((k:num->num) j)
                         (k j - 1 - t)`;
    `m:num`; `x:num->A`] BLOCK_BASIS_VECTOR_INDEPENDENT) THEN
  REWRITE_TAC[GSYM RESTRICT_SCALARS_SUM_MODULE; RESTRICT_SCALARS;
              BLOCK_BASIS_VECTOR_RESTRICT_SCALARS] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN
    EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; JORDAN_MODULE_CLAUSES];
    ASM_SIMP_TAC[JORDAN_VECTOR_IN_CARRIER];
    MAP_EVERY X_GEN_TAC [`j:num`; `y:num->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(c:num->A) j IN ring_carrier f` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `(c:num->A) j`; `(k:num->num) j`;
                   `\t. (y:num->A) ((k:num->num) j - 1 - t)`]
      JORDAN_VECTOR_COORDINATES) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      SUBGOAL_THEN
       `{t | t < k j} = IMAGE (\t. (k:num->num) j - 1 - t) {t | t < k j}`
       (fun th -> GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RAND_CONV) [th])
      THENL
       [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `t:num` THEN EQ_TAC THENL
         [DISCH_TAC THEN EXISTS_TAC `(k:num->num) j - 1 - t` THEN
          ASM_ARITH_TAC;
          STRIP_TAC THEN ASM_ARITH_TAC];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o rand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
         [ASM_MESON_TAC[JORDAN_MODULE_CLAUSES; MODULE_IMP_ABELIAN_GROUP; PAIR];
          ARITH_TAC];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `t:num` THEN DISCH_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      DISCH_TAC THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(k:num->num) j - 1 - t`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN ASM_ARITH_TAC];
    REMOVE_THEN "sum" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC JORDAN_BASIS_VECTOR_BLOCK_BASIS_VECTOR THEN
    ASM_REWRITE_TAC[]]);;

let JORDAN_BASIS_VECTOR_SPAN = prove
 (`!(f:A ring) c k m.
        (!j. 1 <= j /\ j <= m ==> c j IN ring_carrier f /\ 1 <= k j)
        ==> module_span f
             (restrict_scalars (poly_const f)
               (sum_module (1..m) (\j. jordan_module f (c j) (k j))))
             (IMAGE (jordan_basis_vector f c k m) (1..nsum(1..m) k)) =
            group_carrier
             (FST(sum_module (1..m) (\j. jordan_module f (c j) (k j))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`;
    `\j. restrict_scalars (poly_const (f:A ring))
           (jordan_module f ((c:num->A) j) ((k:num->num) j))`;
    `k:num->num`;
    `\j t. jordan_vector (f:A ring) ((c:num->A) j) ((k:num->num) j)
                         (k j - 1 - t)`;
    `m:num`] BLOCK_BASIS_VECTOR_SPAN) THEN
  REWRITE_TAC[GSYM RESTRICT_SCALARS_SUM_MODULE; RESTRICT_SCALARS] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN
      EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; JORDAN_MODULE_CLAUSES];
      ASM_SIMP_TAC[JORDAN_VECTOR_IN_CARRIER];
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`jordan_vector (f:A ring) ((c:num->A) j) ((k:num->num) j)`;
        `\t. (k:num->num) j - 1 - t`; `{t:num | t < (k:num->num) j}`]
       (SET_RULE
         `!(f:num->C) g s.
              (!x. x IN s ==> g x IN s /\ g(g x) = x)
              ==> IMAGE (\x. f(g x)) s = IMAGE f s`)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      ANTS_TAC THENL [ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[JORDAN_MODULE_SPAN]];
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:num. x IN s ==> (f:num->C) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    REWRITE_TAC[IN_NUMSEG; BLOCK_BASIS_VECTOR_RESTRICT_SCALARS] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC JORDAN_BASIS_VECTOR_BLOCK_BASIS_VECTOR THEN
    ASM_REWRITE_TAC[]]);;

let JORDAN_BASIS_VECTOR_SHIFT = prove
 (`!(f:A ring) c k m i.
        (!j. 1 <= j /\ j <= m ==> c j IN ring_carrier f /\ 1 <= k j) /\
        1 <= i /\ i <= nsum(1..m) k
        ==> SND(sum_module (1..m) (\j. jordan_module f (c j) (k j)))
             (poly_var f one) (jordan_basis_vector f c k m i) =
            group_mul
             (FST(sum_module (1..m) (\j. jordan_module f (c j) (k j))))
             (SND(sum_module (1..m) (\j. jordan_module f (c j) (k j)))
               (poly_const f (c(ring_matrix_block_index k i)))
               (jordan_basis_vector f c k m i))
             (if nsum(1..ring_matrix_block_index k i - 1) k + 1 < i
              then jordan_basis_vector f c k m (i - 1)
              else group_id(FST(sum_module (1..m)
                                 (\j. jordan_module f (c j) (k j)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->num`; `m:num`; `i:num`] RING_MATRIX_BLOCK_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `j = ring_matrix_block_index k i` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c:num->A) j IN ring_carrier f /\ 1 <= k j`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nsum(1..j-1) k + k j = nsum(1..j) k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSUM_NUMSEG_LAST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. 1 <= l /\ l <= m
        ==> module (poly_ring f (:1))
             (FST(jordan_module (f:A ring) (c l) (k l)),
              SND(jordan_module (f:A ring) (c l) (k l)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[JORDAN_MODULE_CLAUSES; PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(if nsum(1..j-1) k + 1 < i
     then jordan_basis_vector (f:A ring) (c:num->A) (k:num->num) m (i - 1)
     else group_id(FST(sum_module (1..m)
                        (\j. jordan_module (f:A ring) (c j) (k j))))) =
    RESTRICTION (1..m)
     (\l. if l = j then jordan_vector f (c j) (k j) (nsum(1..j) k - i + 1)
          else group_id(FST(jordan_module f (c l) (k l))))`
  SUBST1_TAC THENL
   [COND_CASES_TAC THENL
     [SUBGOAL_THEN `ring_matrix_block_index k (i - 1) = j` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_BLOCK_INDEX_UNIQUE THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[jordan_basis_vector; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      SUBGOAL_THEN `nsum(1..j) k - i + 1 = k j` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `jordan_vector (f:A ring) ((c:num->A) j) ((k:num->num) j) (k j) =
        group_id(FST(jordan_module f (c j) (k j)))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[JORDAN_VECTOR_EQ_0; LE_REFL]; ALL_TAC] THEN
      REWRITE_TAC[sum_module; SUM_GROUP_CLAUSES; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[sum_module; SUM_GROUP_CLAUSES; jordan_basis_vector] THEN
  ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN
   `module (poly_ring f (:1))
     (FST(jordan_module (f:A ring) ((c:num->A) l) ((k:num->num) l)),
      SND(jordan_module f (c l) (k l)))`
  MP_TAC THENL [ASM_MESON_TAC[IN_NUMSEG]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP MODULE_SMUL_ID th) THEN
                       MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
  REPEAT DISCH_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`f:A ring`; `(c:num->A) j`; `(k:num->num) j`;
                  `nsum(1..j) k - i`] JORDAN_VECTOR_SHIFT) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[POLY_VAR_UNIV; POLY_CONST; GROUP_MUL_LID; GROUP_ID]]);;

let JORDAN_BASIS_VECTOR_MATRIX = prove
 (`!(f:A ring) c k m j.
        (!j. 1 <= j /\ j <= m ==> c j IN ring_carrier f /\ 1 <= k j) /\
        nsum(1..m) k = dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
        ==> SND(sum_module (1..m) (\j. jordan_module f (c j) (k j)))
             (poly_var f one) (jordan_basis_vector f c k m j) =
            group_sum
             (FST(sum_module (1..m) (\j. jordan_module f (c j) (k j))))
             (1..dimindex(:N))
             (\i. SND(sum_module (1..m) (\j. jordan_module f (c j) (k j)))
                   (poly_const f ((ring_matrix_jordan f c k:A^N^N)$i$j))
                   (jordan_basis_vector f c k m i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring (f:A ring) (:1)`;
    `\j. jordan_module (f:A ring) ((c:num->A) j) ((k:num->num) j)`;
    `k:num->num`;
    `\j t. jordan_vector (f:A ring) ((c:num->A) j) ((k:num->num) j)
                         (k j - 1 - t)`;
    `m:num`; `poly_var (f:A ring) one`;
    `\l i j. (poly_const f (if j = i then (c:num->A) l
                            else if j = i + 1 then ring_1 f
                            else ring_0 f):(1->num)->A)`]
   BLOCK_BASIS_VECTOR_MATRIX) THEN
  ASM_REWRITE_TAC[EQ_ADD_RCANCEL] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[POLY_VAR_UNIV; JORDAN_VECTOR_IN_CARRIER;
                 JORDAN_MODULE_CLAUSES; JORDAN_VECTOR_MATRIX] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[POLY_CONST] THEN
    REPEAT(COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; RING_1]);
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM JORDAN_BASIS_VECTOR_BLOCK_BASIS_VECTOR; LE_REFL] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM JORDAN_BASIS_VECTOR_BLOCK_BASIS_VECTOR; LE_REFL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RING_MATRIX_JORDAN_BLOCK_DIAGONAL] THEN
    ASM_SIMP_TAC[ring_matrix_block_diagonal; LAMBDA_BETA] THEN
    COND_CASES_TAC THEN REWRITE_TAC[POLY_CONST_0; POLY_RING_CLAUSES]]);;

let RING_MATRIX_JORDAN_POLY_MODULE = prove
 (`!(f:A ring) c k m.
        (!j. 1 <= j /\ j <= m ==> c j IN ring_carrier f /\ 1 <= k j) /\
        nsum(1..m) k = dimindex(:N)
        ==> isomorphic_module (poly_ring f (:1))
             (endomorphism_poly_module f (ring_vector_module f)
                (ring_matrix_vector_mul f (ring_matrix_jordan f c k:A^N^N)),
              sum_module (1..m) (\j. jordan_module f (c j) (k j)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ISOMORPHIC_RING_MATRIX_POLY_MODULE_BASIS THEN
  EXISTS_TAC `jordan_basis_vector (f:A ring) c k m` THEN
  REWRITE_TAC[MODULE_SUM_MODULE; JORDAN_MODULE_CLAUSES] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM) THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_JORDAN THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC JORDAN_BASIS_VECTOR_IN_CARRIER THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC JORDAN_BASIS_VECTOR_SPAN THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:num->A` THEN STRIP_TAC THEN
    MATCH_MP_TAC JORDAN_BASIS_VECTOR_INDEPENDENT THEN
    EXISTS_TAC `c:num->A` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC JORDAN_BASIS_VECTOR_MATRIX THEN ASM_REWRITE_TAC[]]);;

let RING_MATRIX_SIMILAR_SUM_JORDAN_MODULES = prove
 (`!f (A:A^N^N) c k m.
        ~trivial_ring f /\ ring_matrix f A /\
        (!j. 1 <= j /\ j <= m ==> c j IN ring_carrier f /\ 1 <= k j) /\
        isomorphic_module (poly_ring f (:1))
         (endomorphism_poly_module f (ring_vector_module f)
            (ring_matrix_vector_mul f A),
          sum_module (1..m) (\j. jordan_module f (c j) (k j)))
        ==> nsum(1..m) k = dimindex(:N) /\
            ?P. P IN group_carrier(general_linear_group f) /\
                A = ring_matrix_mul f
                     (ring_matrix_mul f P (ring_matrix_jordan f c k))
                     (ring_matrix_inv f P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `A:A^N^N`;
    `sum_module (1..m) (\j. jordan_module (f:A ring) ((c:num->A) j)
                                          ((k:num->num) j))`;
    `jordan_basis_vector (f:A ring) (c:num->A) (k:num->num) m`;
    `nsum(1..m) (k:num->num)`] RING_MATRIX_SIMILAR_POLY_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[MODULE_SUM_MODULE; JORDAN_MODULE_CLAUSES] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC JORDAN_BASIS_VECTOR_IN_CARRIER THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC JORDAN_BASIS_VECTOR_SPAN THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:num->A` THEN STRIP_TAC THEN
      MATCH_MP_TAC JORDAN_BASIS_VECTOR_INDEPENDENT THEN
      EXISTS_TAC `c:num->A` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_JORDAN THEN EXISTS_TAC `m:num` THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC JORDAN_BASIS_VECTOR_MATRIX THEN
    ASM_REWRITE_TAC[]]);;

let RING_MATRIX_JORDAN_FORM = prove
 (`!f (A:A^N^N).
        field f /\ ring_matrix f A
        ==> ((?m c k.
                (!j. 1 <= j /\ j <= m
                     ==> c j IN ring_carrier f /\ 1 <= k j) /\
                isomorphic_module (poly_ring f (:1))
                 (endomorphism_poly_module f (ring_vector_module f)
                    (ring_matrix_vector_mul f A),
                  sum_module (1..m) (\j. jordan_module f (c j) (k j)))) <=>
             poly_splits f (ring_matrix_charpoly f A))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `A:A^N^N`; `c:num->A`; `k:num->num`; `m:num`]
      RING_MATRIX_SIMILAR_SUM_JORDAN_MODULES) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; IN_GENERAL_LINEAR_GROUP] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix f (ring_matrix_jordan f c k:A^N^N)`
    ASSUME_TAC THENL [ASM_MESON_TAC[RING_MATRIX_JORDAN]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV;
                 RING_MATRIX_CHARPOLY_SIMILAR] THEN
    MATCH_MP_TAC POLY_SPLITS_RING_MATRIX_CHARPOLY_JORDAN THEN
    EXISTS_TAC `m:num` THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN
    ASM_SIMP_TAC[JORDAN_FORM; MODULE_RING_VECTOR_MODULE;
                 FINITELY_GENERATED_RING_VECTOR_MODULE;
                 MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL] THEN
    MATCH_MP_TAC POLY_SPLITS_DIVISOR THEN
    EXISTS_TAC `ring_matrix_charpoly f (A:A^N^N)` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM MODULE_TRACE_DET_CHARPOLY_RING_MATRIX_VECTOR_MUL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MONIC_IMP_NONZERO THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; MODULE_CHARPOLY_MONIC;
                   RING_POLYNOMIAL; MODULE_CHARPOLY];
      MATCH_MP_TAC MODULE_MINIMAL_POLYNOMIAL_DIVIDES_MODULE_CHARPOLY THEN
      ASM_SIMP_TAC[MODULE_RING_VECTOR_MODULE;
                   FINITE_FREE_MODULE_RING_VECTOR_MODULE;
                   MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL]]]);;

let RING_MATRIX_SIMILAR_JORDAN_MATRIX = prove
 (`!f (A:A^N^N).
        field f /\ ring_matrix f A
        ==> ((?c k m P.
                (!j. 1 <= j /\ j <= m
                     ==> c j IN ring_carrier f /\ 1 <= k j) /\
                nsum(1..m) k = dimindex(:N) /\
                P IN group_carrier(general_linear_group f) /\
                A = ring_matrix_mul f
                     (ring_matrix_mul f P (ring_matrix_jordan f c k))
                     (ring_matrix_inv f P)) <=>
             poly_splits f (ring_matrix_charpoly f A))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix f (ring_matrix_jordan f c k:A^N^N)`
    ASSUME_TAC THENL [ASM_MESON_TAC[RING_MATRIX_JORDAN]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV;
                 RING_MATRIX_CHARPOLY_SIMILAR] THEN
    MATCH_MP_TAC POLY_SPLITS_RING_MATRIX_CHARPOLY_JORDAN THEN
    EXISTS_TAC `m:num` THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[GSYM RING_MATRIX_JORDAN_FORM] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `c:num->A`
     (X_CHOOSE_THEN `k:num->num` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`c:num->A`; `k:num->num`; `m:num`] THEN
    ASM_REWRITE_TAC[RIGHT_EXISTS_AND_THM] THEN
    MATCH_MP_TAC RING_MATRIX_SIMILAR_SUM_JORDAN_MODULES THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]]);;

(* ------------------------------------------------------------------------- *)
(* Companion bases. companion_vector f d t is the class of X^t in f[X]/(d),  *)
(* the ring_coset of X^t for the ideal (d) (COMPANION_VECTOR_RING_COSET). If *)
(* d is monic of degree n >= 1, these classes for t < n form a basis of      *)
(* f[X]/(d) over f: they are independent (in coordinate form) since a        *)
(* combination lies in (d) only if it is 0, and they span since X maps the   *)
(* class of X^t to that of X^(t+1) and the class of X^n is that of           *)
(* -(d_0 + d_1 X + ... + d_(n-1) X^(n-1)): X acts on them by the companion   *)
(* matrix of d (COMPANION_VECTOR_MATRIX). Here f is any ring.                *)
(* ------------------------------------------------------------------------- *)

let companion_vector = new_definition
 `companion_vector (f:A ring) d t =
        right_coset (ring_additive_group (poly_ring f (:1)))
         (ideal_generated (poly_ring f (:1)) {d})
         (ring_pow (poly_ring f (:1)) (poly_var f one) t)`;;

let COMPANION_VECTOR_RING_COSET = prove
 (`!(f:A ring) d t.
        companion_vector f d t =
        ring_coset (poly_ring f (:1)) (ideal_generated (poly_ring f (:1)) {d})
         (ring_pow (poly_ring f (:1)) (poly_var f one) t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[companion_vector] THEN
  MATCH_MP_TAC RIGHT_COSET_RING_ADDITIVE_GROUP THEN
  SIMP_TAC[IDEAL_GENERATED_SUBSET; RING_POW; POLY_VAR_UNIV]);;

let COMPANION_MODULE_CLAUSES = prove
 (`!(f:A ring) d.
        module (poly_ring f (:1))
         (quotient_module (ring_module (poly_ring f (:1)))
           (ideal_generated (poly_ring f (:1)) {d})) /\
        (!t. companion_vector f d t IN
             group_carrier(FST(quotient_module
               (ring_module (poly_ring f (:1)))
               (ideal_generated (poly_ring f (:1)) {d})))) /\
        (!a t. a IN ring_carrier(poly_ring f (:1))
               ==> SND(quotient_module (ring_module (poly_ring f (:1)))
                        (ideal_generated (poly_ring f (:1)) {d}))
                    a (companion_vector f d t) =
                   right_coset (ring_additive_group (poly_ring f (:1)))
                    (ideal_generated (poly_ring f (:1)) {d})
                    (ring_mul (poly_ring f (:1)) a
                      (ring_pow (poly_ring f (:1)) (poly_var f one) t)))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED] THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                 `ideal_generated (poly_ring f (:1))
                   {d:(1->num)->A}`] QUOTIENT_RING_MODULE_CLAUSES) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[companion_vector; IN_ELIM_THM] THEN CONJ_TAC THENL
   [GEN_TAC THEN
    EXISTS_TAC
     `ring_pow (poly_ring f (:1)) (poly_var f one) t:(1->num)->A` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_POW THEN REWRITE_TAC[POLY_VAR_UNIV];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_POW; POLY_VAR_UNIV]]);;

let COMPANION_VECTOR_SHIFT = prove
 (`!(f:A ring) d t.
        SND(quotient_module (ring_module (poly_ring f (:1)))
             (ideal_generated (poly_ring f (:1)) {d}))
         (poly_var f one) (companion_vector f d t) =
        companion_vector f d (t + 1)`,
  SIMP_TAC[COMPANION_MODULE_CLAUSES; POLY_VAR_UNIV] THEN
  REWRITE_TAC[companion_vector; GSYM ADD1; ring_pow]);;

(* A combination of the classes of 1, X, ..., X^(n-1) is the class of the    *)
(* polynomial with these coefficients.                                       *)
let COMPANION_VECTOR_COMBINATION = prove
 (`!(f:A ring) d n a.
        (!t. t < n ==> a t IN ring_carrier f)
        ==> group_sum (FST(quotient_module (ring_module (poly_ring f (:1)))
                            (ideal_generated (poly_ring f (:1)) {d})))
             {t | t < n}
             (\t. SND(quotient_module (ring_module (poly_ring f (:1)))
                       (ideal_generated (poly_ring f (:1)) {d}))
                   (poly_const f (a t)) (companion_vector f d t)) =
            right_coset (ring_additive_group (poly_ring f (:1)))
             (ideal_generated (poly_ring f (:1)) {d})
             (ring_sum (poly_ring f (:1)) {t | t < n}
               (\t. ring_mul (poly_ring f (:1)) (poly_const f (a t))
                     (ring_pow (poly_ring f (:1)) (poly_var f one) t)))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST(quotient_module (ring_module (poly_ring f (:1)))
                    (ideal_generated (poly_ring f (:1)) {d})))
     {t | t < n}
     (\t. right_coset (ring_additive_group (poly_ring f (:1)))
           (ideal_generated (poly_ring f (:1)) {d})
           (ring_mul (poly_ring f (:1)) (poly_const f ((a:num->A) t))
              (ring_pow (poly_ring f (:1)) (poly_var f one) t)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[COMPANION_MODULE_CLAUSES; POLY_CONST];
    MATCH_MP_TAC GROUP_SUM_QUOTIENT_RING_MODULE THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; POLY_CONST; POLY_VAR_UNIV]]);;

let COMPANION_VECTOR_TOP = prove
 (`!(f:A ring) d.
        d IN ring_carrier(poly_ring f (:1)) /\ monic f d
        ==> companion_vector f d (poly_deg f d) =
            group_sum (FST(quotient_module (ring_module (poly_ring f (:1)))
                            (ideal_generated (poly_ring f (:1)) {d})))
             {t | t < poly_deg f d}
             (\t. SND(quotient_module (ring_module (poly_ring f (:1)))
                       (ideal_generated (poly_ring f (:1)) {d}))
                   (poly_const f (ring_neg f (coeff t d)))
                   (companion_vector f d t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_polynomial f (d:(1->num)->A)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. coeff k (d:(1->num)->A) IN ring_carrier f` ASSUME_TAC
  THENL
   [ASM_MESON_TAC[COEFF_IN_CARRIER; RING_POLYNOMIAL_IMP_POWERSERIES];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) COMPANION_VECTOR_COMBINATION o
    rand o snd) THEN
  ASM_SIMP_TAC[RING_NEG; COEFF_IN_CARRIER;
               RING_POLYNOMIAL_IMP_POWERSERIES] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                 `ideal_generated (poly_ring f (:1))
                   {d:(1->num)->A}`] QUOTIENT_RING_MODULE_CLAUSES) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN STRIP_TAC THEN
  REWRITE_TAC[companion_vector] THEN
  ASM_SIMP_TAC[RING_POW; POLY_VAR_UNIV; RING_SUM] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_SUB; RING_POW; POLY_VAR_UNIV;
               RING_SUM] THEN
  SUBGOAL_THEN
   `ring_sub (poly_ring f (:1))
     (ring_pow (poly_ring f (:1)) (poly_var f one) (poly_deg f d))
     (ring_sum (poly_ring f (:1)) {t | t < poly_deg f d}
       (\t. ring_mul (poly_ring f (:1))
             (poly_const f (ring_neg f (coeff t d)))
             (ring_pow (poly_ring f (:1)) (poly_var f one) t))) =
    (d:(1->num)->A)`
  SUBST1_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[RING_DIVIDES_REFL]] THEN
  REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `k:num` THEN
  SUBGOAL_THEN
   `!p q. ring_sub (poly_ring f (:1)) p q = poly_sub (f:A ring) p q`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[COEFF_POLY_SUB] THEN
  MP_TAC(ISPECL [`f:A ring`; `\t. ring_neg f (coeff t (d:(1->num)->A))`;
                 `poly_deg f (d:(1->num)->A)`; `k:num`]
    COEFF_RING_SUM_MONOMIALS) THEN
  ASM_SIMP_TAC[RING_NEG; COEFF_IN_CARRIER;
               RING_POLYNOMIAL_IMP_POWERSERIES] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM POLY_POW_ALT; COEFF_POLY_VARPOW] THEN
  ASM_CASES_TAC `k = poly_deg f (d:(1->num)->A)` THENL
   [ASM_REWRITE_TAC[LT_REFL] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[monic]) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; RING_1];
    ASM_REWRITE_TAC[]] THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_LZERO; RING_NEG_NEG; RING_NEG; COEFF_IN_CARRIER;
                 RING_POLYNOMIAL_IMP_POWERSERIES];
    ASM_SIMP_TAC[RING_SUB_REFL; RING_0] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC COEFF_ABOVE_DEG THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let COMPANION_VECTOR_MATRIX = prove
 (`!(f:A ring) d u.
        d IN ring_carrier(poly_ring f (:1)) /\ monic f d /\ u < poly_deg f d
        ==> SND(quotient_module (ring_module (poly_ring f (:1)))
                 (ideal_generated (poly_ring f (:1)) {d}))
             (poly_var f one) (companion_vector f d u) =
            group_sum
             (FST(quotient_module (ring_module (poly_ring f (:1)))
                   (ideal_generated (poly_ring f (:1)) {d})))
             {t | t < poly_deg f d}
             (\t. SND(quotient_module (ring_module (poly_ring f (:1)))
                       (ideal_generated (poly_ring f (:1)) {d}))
                   (poly_const f
                     (if t = u + 1 then ring_1 f
                      else if u + 1 = poly_deg f d
                           then ring_neg f (coeff t d) else ring_0 f))
                   (companion_vector f d t))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPANION_VECTOR_SHIFT] THEN
  ASM_CASES_TAC `u + 1 = poly_deg f (d:(1->num)->A)` THENL
   [ASM_SIMP_TAC[COMPANION_VECTOR_TOP] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    SIMP_TAC[IN_ELIM_THM; LT_IMP_NE];
    ALL_TAC] THEN
  SUBGOAL_THEN `u + 1 < poly_deg f (d:(1->num)->A)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`f:A ring`; `d:(1->num)->A`] COMPANION_MODULE_CLAUSES) THEN
  ABBREV_TAC
   `Q = quotient_module (ring_module (poly_ring f (:1)))
         (ideal_generated (poly_ring f (:1)) {(d:(1->num)->A)})` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_1_SMUL_GEN) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_0_SMUL_GEN) THEN
  REWRITE_TAC[CONJUNCT2 POLY_RING_CLAUSES; GSYM POLY_CONST_0;
              GSYM POLY_CONST_1] THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[COND_RAND; COND_RATOR; GROUP_SUM_DELTA; IN_ELIM_THM]);;

let COMPANION_VECTOR_COORDINATES = prove
 (`!(f:A ring) d a.
        d IN ring_carrier(poly_ring f (:1)) /\ monic f d /\
        (!t. t < poly_deg f d ==> a t IN ring_carrier f) /\
        group_sum (FST(quotient_module (ring_module (poly_ring f (:1)))
                        (ideal_generated (poly_ring f (:1)) {d})))
         {t | t < poly_deg f d}
         (\t. SND(quotient_module (ring_module (poly_ring f (:1)))
                   (ideal_generated (poly_ring f (:1)) {d}))
               (poly_const f (a t)) (companion_vector f d t)) =
        group_id(FST(quotient_module (ring_module (poly_ring f (:1)))
                      (ideal_generated (poly_ring f (:1)) {d})))
        ==> !t. t < poly_deg f d ==> a t = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `n = poly_deg f (d:(1->num)->A)` THEN
  ABBREV_TAC
   `q = ring_sum (poly_ring f (:1)) {t | t < n}
         (\t. ring_mul (poly_ring f (:1)) (poly_const f ((a:num->A) t))
               (ring_pow (poly_ring f (:1)) (poly_var f one) t))` THEN
  SUBGOAL_THEN `!k. coeff k (q:(1->num)->A) = if k < n then a k else ring_0 f`
  ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN GEN_TAC THEN MATCH_MP_TAC COEFF_RING_SUM_MONOMIALS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `q IN ring_carrier(poly_ring (f:A ring) (:1))` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides (poly_ring f (:1)) d (q:(1->num)->A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `d:(1->num)->A`; `n:num`; `a:num->A`]
      COMPANION_VECTOR_COMBINATION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                   `ideal_generated (poly_ring f (:1))
                     {d:(1->num)->A}`] QUOTIENT_RING_MODULE_CLAUSES) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ];
    ALL_TAC] THEN
  X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(q:(1->num)->A) = poly_0 f` ASSUME_TAC THENL
   [REFUTE_THEN ASSUME_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `d:(1->num)->A`; `q:(1->num)->A`]
      POLY_DEG_DIVIDES_LE_MONIC) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `q:(1->num)->A`; `n - 1`]
      POLY_DEG_LE_COEFF_EQ) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> ~r) ==> (q <=> p) ==> ~r`) THEN
    CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REWRITE_TAC[NOT_LE] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `coeff:num->((1->num)->A)->A`)) (concl th))) THEN
  ASM_REWRITE_TAC[COEFF_POLY_0] THEN MESON_TAC[]);;

let COMPANION_MODULE_SPAN = prove
 (`!(f:A ring) d.
        d IN ring_carrier(poly_ring f (:1)) /\ monic f d /\
        1 <= poly_deg f d
        ==> module_span f
             (restrict_scalars (poly_const f)
               (quotient_module (ring_module (poly_ring f (:1)))
                 (ideal_generated (poly_ring f (:1)) {d})))
             (IMAGE (companion_vector f d) {t | t < poly_deg f d}) =
            group_carrier
             (FST(quotient_module (ring_module (poly_ring f (:1)))
                   (ideal_generated (poly_ring f (:1)) {d})))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:A ring`; `d:(1->num)->A`] COMPANION_VECTOR_TOP) THEN
  MP_TAC(SPECL [`f:A ring`; `d:(1->num)->A`] COMPANION_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`;
    `restrict_scalars (poly_const f)
      (quotient_module (ring_module (poly_ring f (:1)))
        (ideal_generated (poly_ring f (:1)) {d:(1->num)->A}))`]
   (MODULE_VAR_RULE MODULE_SPAN_CLOSED)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN
    EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    REWRITE_TAC[RESTRICT_SCALARS] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `!t. t < poly_deg f d
        ==> companion_vector f d t IN
            module_span f
             (restrict_scalars (poly_const f)
               (quotient_module (ring_module (poly_ring f (:1)))
                 (ideal_generated (poly_ring f (:1)) {d:(1->num)->A})))
             (IMAGE (companion_vector f d) {t | t < poly_deg f d})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SPAN_INC_GEN THEN
    ASM_REWRITE_TAC[RESTRICT_SCALARS; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC POLY_MODULE_SPAN_VAR_STABLE THEN
  EXISTS_TAC `companion_vector (f:A ring) d 0` THEN
  ASM_SIMP_TAC[FORALL_IN_IMAGE; IN_ELIM_THM; LE_1; COMPANION_VECTOR_SHIFT] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `t + 1 < poly_deg f (d:(1->num)->A)` THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `t + 1 = poly_deg f (d:(1->num)->A)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC IN_SUBGROUP_SUM THEN
    ASM_SIMP_TAC[subgroup_of; SUBSET; IN_ELIM_THM; RING_NEG;
                 COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL];
    MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                   `ideal_generated (poly_ring f (:1))
                     {d:(1->num)->A}`] QUOTIENT_RING_MODULE_CLAUSES) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `y:(1->num)->A` THEN DISCH_TAC THEN
    EXISTS_TAC `y:(1->num)->A` THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[RING_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The block companion matrix. ring_matrix_companion r d takes a sequence d  *)
(* of polynomials: it is the block diagonal matrix (with                     *)
(* ring_matrix_block_diagonal above) that has the companion matrices of      *)
(* d(1), d(2), ... as its blocks, the l-th of size poly_deg r (d l): 1 just  *)
(* below the diagonal and the negated coefficients of d(l) in the last       *)
(* column of the l-th block. The companion matrix of one polynomial p whose  *)
(* degree is the size of the matrix is ring_matrix_companion r (\l. p). For  *)
(* monic d(1), ..., d(s), X acts on the companion bases of the summands      *)
(* f[X]/(d(i)), listed block by block, by this matrix                        *)
(* (COMPANION_BASIS_VECTOR_MATRIX, from COMPANION_VECTOR_MATRIX and          *)
(* BLOCK_BASIS_VECTOR_MATRIX), so the f[X]-module of the matrix is the sum   *)
(* of the f[X]/(d(i)) (RING_MATRIX_COMPANION_POLY_MODULE).                   *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_companion = new_definition
 `(ring_matrix_companion (r:A ring) (d:num->(1->num)->A)):A^N^N =
        ring_matrix_block_diagonal r (\l. poly_deg r (d l))
         (\l i j. if i = j + 1 then ring_1 r
                  else if j = poly_deg r (d l)
                  then ring_neg r (coeff (i - 1) (d l))
                  else ring_0 r)`;;

(* The entries of the block companion matrix by the positions i and j        *)
(* themselves: 1 just below the diagonal inside a block, and in the last     *)
(* column of a block the negated coefficients of its polynomial.             *)
let RING_MATRIX_COMPANION_COMPONENT = prove
 (`!(f:A ring) d s i j.
        nsum(1..s) (\l. poly_deg f (d l)) = dimindex(:N) /\
        1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
        ==> (ring_matrix_companion f d:A^N^N)$i$j =
            if ring_matrix_block_index (\l. poly_deg f (d l)) i =
               ring_matrix_block_index (\l. poly_deg f (d l)) j
            then if i = j + 1 then ring_1 f
                 else if j = nsum(1..ring_matrix_block_index
                                     (\l. poly_deg f (d l)) j)
                                 (\l. poly_deg f (d l))
                 then ring_neg f
                       (coeff (i - nsum(1..ring_matrix_block_index
                                           (\l. poly_deg f (d l)) j - 1)
                                       (\l. poly_deg f (d l)) - 1)
                              (d(ring_matrix_block_index
                                   (\l. poly_deg f (d l)) j)))
                 else ring_0 f
            else ring_0 f`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_matrix_companion; ring_matrix_block_diagonal;
               LAMBDA_BETA] THEN
  ABBREV_TAC `k = \l. poly_deg f ((d:num->(1->num)->A) l)` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:num->num`; `s:num`; `i:num`] RING_MATRIX_BLOCK_INDEX) THEN
  MP_TAC(SPECL [`k:num->num`; `s:num`; `j:num`] RING_MATRIX_BLOCK_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l = ring_matrix_block_index k j` THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num->num`; `l:num`] NSUM_NUMSEG_LAST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(k:num->num) l = poly_deg f ((d:num->(1->num)->A) l)`
  (SUBST1_TAC o SYM) THENL [EXPAND_TAC "k" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(i - nsum(1..l-1) k = (j - nsum(1..l-1) k) + 1 <=> i = j + 1) /\
    (j - nsum(1..l-1) k = k l <=> j = nsum(1..l) k)`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]);;

let RING_MATRIX_COMPANION = prove
 (`!(f:A ring) s d.
        (!i. 1 <= i /\ i <= s ==> d i IN ring_carrier(poly_ring f (:1))) /\
        nsum(1..s) (\i. poly_deg f (d i)) = dimindex(:N)
        ==> ring_matrix f (ring_matrix_companion f d:A^N^N)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_matrix_companion; ring_matrix_block_diagonal;
               LAMBDA_BETA] THEN
  MP_TAC(SPECL [`\i. poly_deg f ((d:num->(1->num)->A) i)`; `s:num`; `i:num`]
    RING_MATRIX_BLOCK_INDEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]) THEN
  MATCH_MP_TAC RING_NEG THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
  REWRITE_TAC[RING_POLYNOMIAL] THEN ASM_MESON_TAC[]);;

let COMPANION_BASIS_VECTOR_MATRIX = prove
 (`!(f:A ring) s (d:num->(1->num)->A) j.
        (!i. 1 <= i /\ i <= s
             ==> d i IN ring_carrier(poly_ring f (:1)) /\ monic f (d i)) /\
        nsum(1..s) (\i. poly_deg f (d i)) = dimindex(:N) /\
        1 <= j /\ j <= dimindex(:N)
        ==> SND(sum_module (1..s)
                 (\i. quotient_module (ring_module (poly_ring f (:1)))
                       (ideal_generated (poly_ring f (:1)) {d i})))
             (poly_var f one)
             (block_basis_vector
               (\i. quotient_module (ring_module (poly_ring f (:1)))
                     (ideal_generated (poly_ring f (:1)) {d i}))
               (\i. poly_deg f (d i)) (\i. companion_vector f (d i)) s j) =
            group_sum
             (FST(sum_module (1..s)
                   (\i. quotient_module (ring_module (poly_ring f (:1)))
                         (ideal_generated (poly_ring f (:1)) {d i}))))
             (1..dimindex(:N))
             (\i. SND(sum_module (1..s)
                       (\i. quotient_module (ring_module (poly_ring f (:1)))
                             (ideal_generated (poly_ring f (:1)) {d i})))
                   (poly_const f ((ring_matrix_companion f d:A^N^N)$i$j))
                   (block_basis_vector
                     (\i. quotient_module (ring_module (poly_ring f (:1)))
                           (ideal_generated (poly_ring f (:1)) {d i}))
                     (\i. poly_deg f (d i)) (\i. companion_vector f (d i))
                     s i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring (f:A ring) (:1)`;
    `\i. quotient_module (ring_module (poly_ring f (:1)))
           (ideal_generated (poly_ring f (:1)) {(d:num->(1->num)->A) i})`;
    `\i. poly_deg f ((d:num->(1->num)->A) i)`;
    `\i. companion_vector f ((d:num->(1->num)->A) i)`; `s:num`;
    `poly_var (f:A ring) one`;
    `\l i j. (poly_const f
               (if i = j + 1 then ring_1 f
                else if j = poly_deg f ((d:num->(1->num)->A) l)
                     then ring_neg f (coeff (i - 1) (d l)) else ring_0 f)
              :(1->num)->A)`]
   BLOCK_BASIS_VECTOR_MATRIX) THEN
  ASM_REWRITE_TAC[EQ_ADD_RCANCEL; ADD_SUB] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[COMPANION_MODULE_CLAUSES; POLY_VAR_UNIV;
                 COMPANION_VECTOR_MATRIX; POLY_CONST] THEN
    REPEAT STRIP_TAC THEN
    REPEAT(COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]) THEN
    MATCH_MP_TAC RING_NEG THEN MATCH_MP_TAC COEFF_IN_CARRIER THEN
    MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL];
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ring_matrix_companion; ring_matrix_block_diagonal;
                 LAMBDA_BETA] THEN
    COND_CASES_TAC THEN REWRITE_TAC[POLY_CONST_0; POLY_RING_CLAUSES]]);;

let RING_MATRIX_COMPANION_POLY_MODULE = prove
 (`!(f:A ring) s d.
        (!i. 1 <= i /\ i <= s
             ==> d i IN ring_carrier(poly_ring f (:1)) /\
                 monic f (d i) /\ 1 <= poly_deg f (d i)) /\
        nsum(1..s) (\i. poly_deg f (d i)) = dimindex(:N)
        ==> isomorphic_module (poly_ring f (:1))
             (endomorphism_poly_module f (ring_vector_module f)
                (ring_matrix_vector_mul f (ring_matrix_companion f d:A^N^N)),
              sum_module (1..s)
               (\i. quotient_module (ring_module (poly_ring f (:1)))
                     (ideal_generated (poly_ring f (:1)) {d i})))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ISOMORPHIC_RING_MATRIX_POLY_MODULE_BASIS THEN
  EXISTS_TAC
   `block_basis_vector
     (\i. quotient_module (ring_module (poly_ring f (:1)))
           (ideal_generated (poly_ring f (:1)) {(d:num->(1->num)->A) i}))
     (\i. poly_deg f (d i)) (\i. companion_vector f (d i)) s` THEN
  REWRITE_TAC[MODULE_SUM_MODULE; COMPANION_MODULE_CLAUSES] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM) THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_COMPANION THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BLOCK_BASIS_VECTOR_IN_CARRIER THEN
    ASM_REWRITE_TAC[COMPANION_MODULE_CLAUSES];
    MATCH_MP_TAC BLOCK_BASIS_VECTOR_SPAN_RESTRICT_SCALARS THEN
    EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
    ASM_SIMP_TAC[COMPANION_MODULE_CLAUSES; COMPANION_MODULE_SPAN;
                 RING_HOMOMORPHISM_POLY_CONST];
    MATCH_MP_TAC BLOCK_BASIS_VECTOR_INDEPENDENT_RESTRICT_SCALARS THEN
    EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
    ASM_SIMP_TAC[COMPANION_MODULE_CLAUSES; RING_HOMOMORPHISM_POLY_CONST;
                 ETA_AX] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC COMPANION_VECTOR_COORDINATES THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC COMPANION_BASIS_VECTOR_MATRIX THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The matrix forms. Over a field every square matrix is similar to the      *)
(* block companion matrix of its invariant factors: the companion bases of   *)
(* the summands f[X]/(d(i)) combine into a basis of their sum in which X     *)
(* acts by ring_matrix_companion. Two matrices over any ring r are similar   *)
(* iff the modules over r[X] that they define are isomorphic                 *)
(* (RING_MATRIX_SIMILAR_ENDOMORPHISM_POLY_MODULE above), and over a field    *)
(* two sums of Jordan modules are isomorphic iff they have the same number   *)
(* of blocks jordan_module f c k for each c and k                            *)
(* (ISOMORPHIC_SUM_JORDAN_MODULES). So two matrices with Jordan              *)
(* decompositions are similar iff the numbers of blocks agree                *)
(* (RING_MATRIX_SIMILAR_JORDAN_BLOCKS). For the canonical forms themselves:  *)
(* two Jordan matrices are similar iff they have the same number of blocks   *)
(* of each size for each c (RING_MATRIX_SIMILAR_JORDAN_MATRICES), and two    *)
(* block companion matrices of chains of monic nonconstant polynomials, each *)
(* dividing the next, are similar iff the chains are equal                   *)
(* (RING_MATRIX_SIMILAR_COMPANION_MATRICES).                                 *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_SIMILAR_COMPANION_MATRIX = prove
 (`!f (A:A^N^N).
        field f /\ ring_matrix f A
        ==> ?s d P.
              (!i. 1 <= i /\ i <= s
                   ==> d i IN ring_carrier(poly_ring f (:1)) /\
                       monic f (d i) /\ 1 <= poly_deg f (d i)) /\
              (!i. 1 <= i /\ i < s
                   ==> ring_divides (poly_ring f (:1)) (d i) (d(i + 1))) /\
              nsum(1..s) (\i. poly_deg f (d i)) = dimindex(:N) /\
              P IN group_carrier(general_linear_group f) /\
              A = ring_matrix_mul f
                   (ring_matrix_mul f P (ring_matrix_companion f d))
                   (ring_matrix_inv f P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_NONTRIVIAL_RING) THEN
  MP_TAC(ISPECL [`f:A ring`; `A:A^N^N`]
    RING_MATRIX_RATIONAL_CANONICAL_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `d:num->(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`s:num`; `d:num->(1->num)->A`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `A:A^N^N`;
    `sum_module (1..s)
      (\i. quotient_module (ring_module (poly_ring f (:1)))
            (ideal_generated (poly_ring f (:1)) {(d:num->(1->num)->A) i}))`;
    `block_basis_vector
      (\i. quotient_module (ring_module (poly_ring f (:1)))
            (ideal_generated (poly_ring f (:1)) {(d:num->(1->num)->A) i}))
      (\i. poly_deg f (d i)) (\i. companion_vector f (d i)) s`;
    `nsum(1..s) (\i. poly_deg f ((d:num->(1->num)->A) i))`]
   RING_MATRIX_SIMILAR_POLY_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[MODULE_SUM_MODULE; COMPANION_MODULE_CLAUSES] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC BLOCK_BASIS_VECTOR_IN_CARRIER THEN
      ASM_REWRITE_TAC[COMPANION_MODULE_CLAUSES];
      MATCH_MP_TAC BLOCK_BASIS_VECTOR_SPAN_RESTRICT_SCALARS THEN
      EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
      ASM_SIMP_TAC[COMPANION_MODULE_CLAUSES; COMPANION_MODULE_SPAN;
                   RING_HOMOMORPHISM_POLY_CONST];
      MATCH_MP_TAC BLOCK_BASIS_VECTOR_INDEPENDENT_RESTRICT_SCALARS THEN
      EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
      ASM_SIMP_TAC[COMPANION_MODULE_CLAUSES; RING_HOMOMORPHISM_POLY_CONST;
                   ETA_AX] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC COMPANION_VECTOR_COORDINATES THEN ASM_SIMP_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_COMPANION THEN EXISTS_TAC `s:num` THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC COMPANION_BASIS_VECTOR_MATRIX THEN
    ASM_SIMP_TAC[]]);;

let RING_MATRIX_SIMILAR_JORDAN_BLOCKS = prove
 (`!f (A:A^N^N) B m c k m' c' k'.
        field f /\ ring_matrix f A /\ ring_matrix f B /\
        (!j. 1 <= j /\ j <= m ==> c j IN ring_carrier f /\ 1 <= k j) /\
        (!j. 1 <= j /\ j <= m' ==> c' j IN ring_carrier f /\ 1 <= k' j) /\
        isomorphic_module (poly_ring f (:1))
         (endomorphism_poly_module f (ring_vector_module f)
            (ring_matrix_vector_mul f A),
          sum_module (1..m) (\j. jordan_module f (c j) (k j))) /\
        isomorphic_module (poly_ring f (:1))
         (endomorphism_poly_module f (ring_vector_module f)
            (ring_matrix_vector_mul f B),
          sum_module (1..m') (\j. jordan_module f (c' j) (k' j)))
        ==> ((?P. P IN group_carrier(general_linear_group f) /\
                  A = ring_matrix_mul f (ring_matrix_mul f P B)
                                        (ring_matrix_inv f P)) <=>
             !d n. CARD {j | j IN 1..m /\ c j = d /\ k j = n} =
                   CARD {j | j IN 1..m' /\ c' j = d /\ k' j = n})`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_SIMILAR_ENDOMORPHISM_POLY_MODULE] THEN
  W(MP_TAC o PART_MATCH (rand o rand) ISOMORPHIC_SUM_JORDAN_MODULES o
    rand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_CONG THEN ASM_REWRITE_TAC[]);;

let RING_MATRIX_SIMILAR_JORDAN_MATRICES = prove
 (`!(f:A ring) c k m c' k' m'.
        field f /\
        (!j. 1 <= j /\ j <= m ==> c j IN ring_carrier f /\ 1 <= k j) /\
        nsum(1..m) k = dimindex(:N) /\
        (!j. 1 <= j /\ j <= m' ==> c' j IN ring_carrier f /\ 1 <= k' j) /\
        nsum(1..m') k' = dimindex(:N)
        ==> ((?P. P IN group_carrier(general_linear_group f) /\
                  (ring_matrix_jordan f c k:A^N^N) =
                  ring_matrix_mul f
                   (ring_matrix_mul f P (ring_matrix_jordan f c' k'))
                   (ring_matrix_inv f P)) <=>
             !d n. CARD {j | j IN 1..m /\ c j = d /\ k j = n} =
                   CARD {j | j IN 1..m' /\ c' j = d /\ k' j = n})`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_SIMILAR_JORDAN_BLOCKS THEN
  ASM_SIMP_TAC[RING_MATRIX_JORDAN_POLY_MODULE] THEN
  ASM_MESON_TAC[RING_MATRIX_JORDAN]);;

let RING_MATRIX_SIMILAR_COMPANION_MATRICES = prove
 (`!(f:A ring) s (d:num->(1->num)->A) s' d'.
        field f /\
        (!i. 1 <= i /\ i <= s
             ==> d i IN ring_carrier(poly_ring f (:1)) /\
                 monic f (d i) /\ 1 <= poly_deg f (d i)) /\
        (!i. 1 <= i /\ i < s
             ==> ring_divides (poly_ring f (:1)) (d i) (d(i + 1))) /\
        nsum(1..s) (\i. poly_deg f (d i)) = dimindex(:N) /\
        (!i. 1 <= i /\ i <= s'
             ==> d' i IN ring_carrier(poly_ring f (:1)) /\
                 monic f (d' i) /\ 1 <= poly_deg f (d' i)) /\
        (!i. 1 <= i /\ i < s'
             ==> ring_divides (poly_ring f (:1)) (d' i) (d'(i + 1))) /\
        nsum(1..s') (\i. poly_deg f (d' i)) = dimindex(:N)
        ==> ((?P. P IN group_carrier(general_linear_group f) /\
                  (ring_matrix_companion f d:A^N^N) =
                  ring_matrix_mul f
                   (ring_matrix_mul f P (ring_matrix_companion f d'))
                   (ring_matrix_inv f P)) <=>
             s = s' /\ !i. 1 <= i /\ i <= s ==> d i = d' i)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_MATRIX_SIMILAR_INVARIANT_FACTORS THEN
  ASM_SIMP_TAC[RING_MATRIX_COMPANION_POLY_MODULE] THEN
  ASM_MESON_TAC[RING_MATRIX_COMPANION]);;
