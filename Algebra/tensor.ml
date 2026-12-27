(* ========================================================================= *)
(* Tensor products of modules and extension of scalars.                      *)
(*                                                                           *)
(* For modules M and N over a commutative ring r, in the sense of            *)
(* Algebra/modules.ml, tensor_module r (M,N) is the tensor product: the free *)
(* module on the pairs of elements of M and N modulo the span of the         *)
(* bilinearity relations. pure_tensor r (M,N) x y is the pure tensor         *)
(* x (x) y, and tensor_lift r (M,N) P b is the homomorphism through which a  *)
(* bilinear map b into P factors (TENSOR_MODULE_UNIVERSAL). The first part   *)
(* of the file has the functoriality (tensor_module_map), the unit, symmetry *)
(* and associativity isomorphisms, products, direct sums and free modules,   *)
(* (r/j) (x) M = M/jM, the tensor-Hom adjunction                             *)
(* (MODULE_ISOMORPHISM_TENSOR_HOM), right exactness                          *)
(* (TENSOR_MODULE_RIGHT_EXACT) and the dual of a tensor product.             *)
(*                                                                           *)
(* The second part is the extension of scalars along a ring homomorphism h   *)
(* from r to s: base_change_module (r,s) h M is the s-module s (x)_r M, with *)
(* its universal property, the induced maps (base_change_map), free modules, *)
(* quotients, cancellation and transitivity (BASE_CHANGE_TRANSITIVE).        *)
(*                                                                           *)
(* The reference is Atiyah-Macdonald, Introduction to Commutative Algebra.   *)
(* As in Algebra/modules.ml, C_PAIR is the definition of the constant c at   *)
(* explicit pairs (G,e), and X_GEN is the form of the theorem X for module   *)
(* variables.                                                                *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Algebra/modules.ml";;
needs "Algebra/vectorspaces.ml";;

(* ========================================================================= *)
(* Tensor products of modules over a commutative ring.                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The bilinearity relations. For a map u from M and N into a module P,      *)
(* module_bilinear_relations r (M,N,P) u is the set of the differences       *)
(* u (x + x') y - (u x y + u x' y), u x (y + y') - (u x y + u x y'),         *)
(* u (a x) y - a (u x y) and u x (a y) - a (u x y) in P, which are all zero  *)
(* exactly when u is bilinear. Quotienting P by their span makes u bilinear, *)
(* and a homomorphism h on P such that h o u is bilinear kills that span.    *)
(* The relations depend on M and N only through their groups and the scalars *)
(* on the carriers.                                                          *)
(* ------------------------------------------------------------------------- *)

let module_bilinear_relations = new_definition
 `module_bilinear_relations (r:A ring)
        (M:B group#(A->B->B),N:C group#(A->C->C),P:D group#(A->D->D))
        (u:B->C->D) =
        {group_div (FST P) (u (group_mul (FST M) x x') y)
                           (group_mul (FST P) (u x y) (u x' y)) |
         x,x',y | x IN group_carrier(FST M) /\ x' IN group_carrier(FST M) /\
                  y IN group_carrier(FST N)} UNION
        {group_div (FST P) (u x (group_mul (FST N) y y'))
                           (group_mul (FST P) (u x y) (u x y')) |
         x,y,y' | x IN group_carrier(FST M) /\
                  y IN group_carrier(FST N) /\
                  y' IN group_carrier(FST N)} UNION
        {group_div (FST P) (u (SND M a x) y) (SND P a (u x y)) |
         a,x,y | a IN ring_carrier r /\
                 x IN group_carrier(FST M) /\ y IN group_carrier(FST N)} UNION
        {group_div (FST P) (u x (SND N a y)) (SND P a (u x y)) |
         a,x,y | a IN ring_carrier r /\
                 x IN group_carrier(FST M) /\ y IN group_carrier(FST N)}`;;

let MODULE_BILINEAR_RELATIONS_PAIR = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) u.
        module_bilinear_relations r ((G,e),(H,f),(P,g)) u =
        {group_div P (u (group_mul G x x') y) (group_mul P (u x y) (u x' y)) |
         x,x',y | x IN group_carrier G /\ x' IN group_carrier G /\
                  y IN group_carrier H} UNION
        {group_div P (u x (group_mul H y y')) (group_mul P (u x y) (u x y')) |
         x,y,y' | x IN group_carrier G /\
                  y IN group_carrier H /\ y' IN group_carrier H} UNION
        {group_div P (u (e a x) y) (g a (u x y)) |
         a,x,y | a IN ring_carrier r /\
                 x IN group_carrier G /\ y IN group_carrier H} UNION
        {group_div P (u x (f a y)) (g a (u x y)) |
         a,x,y | a IN ring_carrier r /\
                 x IN group_carrier G /\ y IN group_carrier H}`,
  REWRITE_TAC[module_bilinear_relations]);;

let MODULE_BILINEAR_RELATIONS = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) u.
        module r (G,e) /\ module r (H,f) /\ module r (P,g)
        ==> (module_bilinear r ((G,e),(H,f),(P,g)) u <=>
             (!x y. x IN group_carrier G /\ y IN group_carrier H
                    ==> u x y IN group_carrier P) /\
             module_bilinear_relations r ((G,e),(H,f),(P,g)) u SUBSET
             {group_id P})`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_BILINEAR; module_bilinear_relations; UNION_SUBSET] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_SING] THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> s)) ==> (p /\ q <=> p /\ s)`) THEN
  DISCH_TAC THEN MODULE_ASM_SIMP_TAC[GROUP_DIV_EQ_ID; GROUP_MUL]);;

let MODULE_BILINEAR_RELATIONS_SUBSET = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) u.
        module r (G,e) /\ module r (H,f) /\ module r (P,g) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier H
               ==> u x y IN group_carrier P)
        ==> module_bilinear_relations r ((G,e),(H,f),(P,g)) u SUBSET
            group_carrier P`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_bilinear_relations; UNION_SUBSET] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  MODULE_ASM_SIMP_TAC[GROUP_DIV; GROUP_MUL]);;

let MODULE_BILINEAR_RELATIONS_SOURCE_EQ = prove
 (`!r G (e:A->B->B) e' H (f:A->C->C) f' (P:D group#(A->D->D)) u.
        (!a x. a IN ring_carrier r /\ x IN group_carrier G
               ==> e' a x = e a x) /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier H
               ==> f' a y = f a y)
        ==> module_bilinear_relations r ((G,e'),(H,f'),P) u =
            module_bilinear_relations r ((G,e),(H,f),P) u`,
  REPLICATE_TAC 7 GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_bilinear_relations] THEN
  MATCH_MP_TAC(SET_RULE
   `(c':D->bool) = c /\ d' = d
    ==> a UNION b UNION c' UNION d' = a UNION b UNION c UNION d`) THEN
  CONJ_TAC THEN MATCH_MP_TAC(SET_RULE
   `(!a x y. P a x y ==> (f:A->B->C->D) a x y = g a x y)
    ==> {f a x y | a,x,y | P a x y} = {g a x y | a,x,y | P a x y}`) THEN
  ASM_SIMP_TAC[]);;

let MODULE_BILINEAR_RELATIONS_INC = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) u.
        (!x x' y.
           x IN group_carrier G /\ x' IN group_carrier G /\
           y IN group_carrier H
           ==> group_div P (u (group_mul G x x') y)
                           (group_mul P (u x y) (u x' y)) IN
               module_bilinear_relations r ((G,e),(H,f),(P,g)) u) /\
        (!x y y'.
           x IN group_carrier G /\
           y IN group_carrier H /\ y' IN group_carrier H
           ==> group_div P (u x (group_mul H y y'))
                           (group_mul P (u x y) (u x y')) IN
               module_bilinear_relations r ((G,e),(H,f),(P,g)) u) /\
        (!a x y.
           a IN ring_carrier r /\ x IN group_carrier G /\ y IN group_carrier H
           ==> group_div P (u (e a x) y) (g a (u x y)) IN
               module_bilinear_relations r ((G,e),(H,f),(P,g)) u) /\
        (!a x y.
           a IN ring_carrier r /\ x IN group_carrier G /\ y IN group_carrier H
           ==> group_div P (u x (f a y)) (g a (u x y)) IN
               module_bilinear_relations r ((G,e),(H,f),(P,g)) u)`,
  REWRITE_TAC[module_bilinear_relations; IN_UNION; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let MODULE_BILINEAR_QUOTIENT_RELATIONS = prove
 (`!r G (e:A->B->B) H (f:A->C->C) W (w:A->D->D) u.
        module r (G,e) /\ module r (H,f) /\ module r (W,w) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier H
               ==> u x y IN group_carrier W)
        ==> module_bilinear r
             ((G,e),(H,f),
              quotient_module (W,w)
               (module_span r (W,w)
                 (module_bilinear_relations r ((G,e),(H,f),(W,w)) u)))
             (\x y. right_coset W
                     (module_span r (W,w)
                       (module_bilinear_relations r ((G,e),(H,f),(W,w)) u))
                     (u x y))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `n = module_span r (W:D group,w:A->D->D)
         (module_bilinear_relations r
           ((G:B group,e:A->B->B),(H:C group,f:A->C->C),(W,w)) u)` THEN
  SUBGOAL_THEN `submodule r (W:D group,w:A->D->D) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN module_bilinear_relations r
               ((G:B group,e:A->B->B),(H:C group,f:A->C->C),
                (W:D group,w:A->D->D)) u
        ==> z IN n`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN EXPAND_TAC "n" THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
    MATCH_MP_TAC MODULE_BILINEAR_RELATIONS_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:D->bool) normal_subgroup_of W` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `W:D group`; `w:A->D->D`; `n:D->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[quotient_module; MODULE_BILINEAR] THEN
  ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_GROUP; IN_ELIM_THM] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MODULE_ASM_SIMP_TAC[QUOTIENT_GROUP_MUL; RIGHT_COSET_EQ; GROUP_MUL;
                      MODULE_BILINEAR_RELATIONS_INC]);;

let MODULE_BILINEAR_RELATIONS_KERNEL = prove
 (`!r G (e:A->B->B) H (f:A->C->C) W (w:A->D->D) P (g:A->E->E) u h.
        module r (G,e) /\ module r (H,f) /\
        module r (W,w) /\ module r (P,g) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier H
               ==> u x y IN group_carrier W) /\
        module_homomorphism r ((W,w),(P,g)) h /\
        module_bilinear r ((G,e),(H,f),(P,g)) (\x y. h(u x y))
        ==> module_span r (W,w)
             (module_bilinear_relations r ((G,e),(H,f),(W,w)) u)
            SUBSET group_kernel (W,P) h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
  CONJ_TAC THENL [ASM_SMT_TAC[SUBMODULE_GROUP_KERNEL]; ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE `(t:D->bool) SUBSET u ==> s INTER t SUBSET u`) THEN
  REWRITE_TAC[module_bilinear_relations; UNION_SUBSET] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; group_kernel; IN_ELIM_THM] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o BETA_RULE o
    GEN_REWRITE_RULE I [MODULE_BILINEAR]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_DIV th) THEN
                       ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL th)) THEN
  MODULE_ASM_SIMP_TAC[GROUP_DIV; GROUP_MUL; GROUP_DIV_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The tensor product. tensor_module r (M,N) is the free module on the pairs *)
(* (x,y) of elements of the carriers of M and N modulo                       *)
(* tensor_relations r (M,N), the span of the bilinearity relations of the    *)
(* basis vectors, and the pure tensor pure_tensor r (M,N) x y is the coset   *)
(* of the basis vector at (x,y). So an element of a tensor product of        *)
(* modules with elements in B and C is a set of functions B#C->A. The tensor *)
(* product is a module for all pairs M and N (MODULE_TENSOR_MODULE), and     *)
(* pure_tensor r (M,N) x y lies in it for all x and y                        *)
(* (PURE_TENSOR_IN_CARRIER): it is the zero of the tensor product when x or  *)
(* y is outside its carrier (PURE_TENSOR_NOT_IN_CARRIER).                    *)
(* ------------------------------------------------------------------------- *)

let tensor_relations = new_definition
 `tensor_relations (r:A ring) (M:B group#(A->B->B),N:C group#(A->C->C)) =
        module_span r
         (free_module r (group_carrier(FST M) CROSS group_carrier(FST N)))
         (module_bilinear_relations r
           (M,N,
            free_module r (group_carrier(FST M) CROSS group_carrier(FST N)))
           (\x y. free_module_basis r
                   (group_carrier(FST M) CROSS group_carrier(FST N)) (x,y)))`;;

let TENSOR_RELATIONS_PAIR = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        tensor_relations r ((G,e),(H,f)) =
        module_span r (free_module r (group_carrier G CROSS group_carrier H))
         (module_bilinear_relations r
           ((G,e),(H,f),free_module r (group_carrier G CROSS group_carrier H))
           (\x y. free_module_basis r (group_carrier G CROSS group_carrier H)
                                    (x,y)))`,
  REWRITE_TAC[tensor_relations]);;

let tensor_module = new_definition
 `tensor_module (r:A ring) (M:B group#(A->B->B),N:C group#(A->C->C)) =
        quotient_module
         (free_module r (group_carrier(FST M) CROSS group_carrier(FST N)))
         (tensor_relations r (M,N))`;;

let TENSOR_MODULE_PAIR = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        tensor_module r ((G,e),(H,f)) =
        quotient_module (free_module r (group_carrier G CROSS group_carrier H))
                        (tensor_relations r ((G,e),(H,f)))`,
  REWRITE_TAC[tensor_module]);;

(* The tensor product as an explicit pair: the quotient group and the scalar *)
(* multiplication of cosets.                                                 *)
let TENSOR_MODULE_ALT = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        tensor_module r ((G,e),(H,f)) =
        quotient_group
         (FST(free_module r (group_carrier G CROSS group_carrier H)))
         (tensor_relations r ((G,e),(H,f))),
        (\a c. group_setmul
                (FST(free_module r (group_carrier G CROSS group_carrier H)))
                (tensor_relations r ((G,e),(H,f)))
                (IMAGE
                  (SND(free_module r (group_carrier G CROSS group_carrier H))
                     a)
                  c))`,
  REWRITE_TAC[tensor_module; quotient_module]);;

let pure_tensor = new_definition
 `pure_tensor (r:A ring) (M:B group#(A->B->B),N:C group#(A->C->C))
                (x:B) (y:C) =
        right_coset
         (FST(free_module r
               (group_carrier(FST M) CROSS group_carrier(FST N))))
         (tensor_relations r (M,N))
         (free_module_basis r
           (group_carrier(FST M) CROSS group_carrier(FST N)) (x,y))`;;

let PURE_TENSOR_PAIR = prove
 (`!r G (e:A->B->B) H (f:A->C->C) x y.
        pure_tensor r ((G,e),(H,f)) x y =
        right_coset
         (FST(free_module r (group_carrier G CROSS group_carrier H)))
         (tensor_relations r ((G,e),(H,f)))
         (free_module_basis r (group_carrier G CROSS group_carrier H) (x,y))`,
  REWRITE_TAC[pure_tensor]);;

let PURE_TENSOR_ALT = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        pure_tensor r ((G,e),(H,f)) =
        \x y. right_coset
               (FST(free_module r (group_carrier G CROSS group_carrier H)))
               (tensor_relations r ((G,e),(H,f)))
               (free_module_basis r (group_carrier G CROSS group_carrier H)
                                  (x,y))`,
  REWRITE_TAC[FUN_EQ_THM; pure_tensor]);;

let SUBMODULE_TENSOR_RELATIONS = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        submodule r (free_module r (group_carrier G CROSS group_carrier H))
                  (tensor_relations r ((G,e),(H,f)))`,
  SIMP_TAC[tensor_relations; SUBMODULE_MODULE_SPAN; MODULE_FREE_MODULE]);;

let NORMAL_SUBGROUP_TENSOR_RELATIONS = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        tensor_relations r ((G,e),(H,f)) normal_subgroup_of
        FST(free_module r (group_carrier G CROSS group_carrier H))`,
  MESON_TAC[MODULE_VAR_RULE SUBMODULE_IMP_NORMAL_SUBGROUP;
            MODULE_FREE_MODULE; SUBMODULE_TENSOR_RELATIONS]);;

let MODULE_TENSOR_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r (tensor_module r (M,N))`,
  SIMP_TAC[FORALL_PAIR_THM; TENSOR_MODULE_PAIR; MODULE_QUOTIENT_MODULE;
           MODULE_FREE_MODULE; SUBMODULE_TENSOR_RELATIONS]);;

let CARRIER_TENSOR_MODULE = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        group_carrier(FST(tensor_module r ((G,e),(H,f)))) =
        IMAGE (right_coset
                (FST(free_module r (group_carrier G CROSS group_carrier H)))
                (tensor_relations r ((G,e),(H,f))))
              (group_carrier
                (FST(free_module r (group_carrier G CROSS group_carrier H))))`,
  REWRITE_TAC[TENSOR_MODULE_ALT] THEN
  SIMP_TAC[QUOTIENT_GROUP; NORMAL_SUBGROUP_TENSOR_RELATIONS; SIMPLE_IMAGE;
           ETA_AX]);;

let PURE_TENSOR_IN_CARRIER = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) x y.
        pure_tensor r (M,N) x y IN group_carrier(FST(tensor_module r (M,N)))`,
  SIMP_TAC[FORALL_PAIR_THM; CARRIER_TENSOR_MODULE; PURE_TENSOR_PAIR;
           FUN_IN_IMAGE; FREE_MODULE_BASIS_IN_FREE_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* Pure tensors. The map (x,y) |-> x (x) y is bilinear, whether or not M and *)
(* N are modules (MODULE_BILINEAR_PURE_TENSOR; PURE_TENSOR_BILINEAR has the  *)
(* clauses as rewrite rules), and x (x) y is zero when x or y is outside its *)
(* carrier (PURE_TENSOR_NOT_IN_CARRIER). So x (x) y is zero when x or y is   *)
(* zero, with no condition on the other argument (PURE_TENSOR_ZERO), and     *)
(* inverses and finite sums can be taken out of either argument.             *)
(* ------------------------------------------------------------------------- *)

let MODULE_BILINEAR_PURE_TENSOR = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module_bilinear r (M,N,tensor_module r (M,N))
                            (pure_tensor r (M,N))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULE_BILINEAR_GEN; PURE_TENSOR_IN_CARRIER] THEN
  REWRITE_TAC[pure_tensor; tensor_module] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `free_module (r:A ring)
      (group_carrier(FST(M:B group#(A->B->B))) CROSS
       group_carrier(FST(N:C group#(A->C->C))))`;
    `tensor_relations r (M:B group#(A->B->B),N:C group#(A->C->C))`]
   (MODULE_VAR_RULE QUOTIENT_MODULE_CLAUSES)) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `free_module (r:A ring)
      (group_carrier(FST(M:B group#(A->B->B))) CROSS
       group_carrier(FST(N:C group#(A->C->C))))`]
   MODULE_SMUL_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE;
              MODULE_VAR_RULE SUBMODULE_TENSOR_RELATIONS] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; GROUP_MUL] THEN
  REWRITE_TAC[tensor_relations] THEN MATCH_MP_TAC MODULE_SPAN_INC_GEN THEN
  ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; GROUP_MUL; GROUP_DIV] THEN
  REWRITE_TAC[module_bilinear_relations; IN_UNION; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

let PURE_TENSOR_BILINEAR = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        (!x y. pure_tensor r ((G,e),(H,f)) x y IN
               group_carrier(FST(tensor_module r ((G,e),(H,f))))) /\
        (!x x' y.
            x IN group_carrier G /\ x' IN group_carrier G /\
            y IN group_carrier H
            ==> pure_tensor r ((G,e),(H,f)) (group_mul G x x') y =
                group_mul (FST(tensor_module r ((G,e),(H,f))))
                 (pure_tensor r ((G,e),(H,f)) x y)
                 (pure_tensor r ((G,e),(H,f)) x' y)) /\
        (!x y y'.
            x IN group_carrier G /\
            y IN group_carrier H /\ y' IN group_carrier H
            ==> pure_tensor r ((G,e),(H,f)) x (group_mul H y y') =
                group_mul (FST(tensor_module r ((G,e),(H,f))))
                 (pure_tensor r ((G,e),(H,f)) x y)
                 (pure_tensor r ((G,e),(H,f)) x y')) /\
        (!a x y.
            a IN ring_carrier r /\
            x IN group_carrier G /\ y IN group_carrier H
            ==> pure_tensor r ((G,e),(H,f)) (e a x) y =
                SND(tensor_module r ((G,e),(H,f))) a
                 (pure_tensor r ((G,e),(H,f)) x y)) /\
        (!a x y.
            a IN ring_carrier r /\
            x IN group_carrier G /\ y IN group_carrier H
            ==> pure_tensor r ((G,e),(H,f)) x (f a y) =
                SND(tensor_module r ((G,e),(H,f))) a
                 (pure_tensor r ((G,e),(H,f)) x y))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`; `(H:C group,f:A->C->C)`]
   MODULE_BILINEAR_PURE_TENSOR) THEN
  SIMP_TAC[MODULE_BILINEAR_GEN; FST; SND; PURE_TENSOR_IN_CARRIER]);;

let PURE_TENSOR_BILINEAR_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        (!x y. pure_tensor r (M,N) x y IN
               group_carrier(FST(tensor_module r (M,N)))) /\
        (!x x' y.
            x IN group_carrier(FST M) /\ x' IN group_carrier(FST M) /\
            y IN group_carrier(FST N)
            ==> pure_tensor r (M,N) (group_mul (FST M) x x') y =
                group_mul (FST(tensor_module r (M,N)))
                 (pure_tensor r (M,N) x y)
                 (pure_tensor r (M,N) x' y)) /\
        (!x y y'.
            x IN group_carrier(FST M) /\
            y IN group_carrier(FST N) /\ y' IN group_carrier(FST N)
            ==> pure_tensor r (M,N) x (group_mul (FST N) y y') =
                group_mul (FST(tensor_module r (M,N)))
                 (pure_tensor r (M,N) x y)
                 (pure_tensor r (M,N) x y')) /\
        (!a x y.
            a IN ring_carrier r /\
            x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
            ==> pure_tensor r (M,N) (SND M a x) y =
                SND(tensor_module r (M,N)) a
                 (pure_tensor r (M,N) x y)) /\
        (!a x y.
            a IN ring_carrier r /\
            x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
            ==> pure_tensor r (M,N) x (SND N a y) =
                SND(tensor_module r (M,N)) a
                 (pure_tensor r (M,N) x y))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PURE_TENSOR_BILINEAR]);;

let MODULE_HOMOMORPHISM_PURE_TENSOR = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        (!y. y IN group_carrier(FST N)
             ==> module_homomorphism r (M,tensor_module r (M,N))
                                     (\x. pure_tensor r (M,N) x y)) /\
        (!x. x IN group_carrier(FST M)
             ==> module_homomorphism r (N,tensor_module r (M,N))
                                     (pure_tensor r (M,N) x))`,
  REWRITE_TAC[REWRITE_RULE[module_bilinear] MODULE_BILINEAR_PURE_TENSOR]);;

let PURE_TENSOR_NOT_IN_CARRIER = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) x y.
        ~(x IN group_carrier(FST M) /\ y IN group_carrier(FST N))
        ==> pure_tensor r (M,N) x y = group_id(FST(tensor_module r (M,N)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `x:B`; `y:C`] THEN
  DISCH_TAC THEN REWRITE_TAC[PURE_TENSOR_PAIR; TENSOR_MODULE_PAIR] THEN
  SIMP_TAC[QUOTIENT_MODULE; NORMAL_SUBGROUP_TENSOR_RELATIONS] THEN
  SUBGOAL_THEN
   `free_module_basis (r:A ring) (group_carrier G CROSS group_carrier H)
                      (x:B,y:C) =
    group_id(FST(free_module r (group_carrier G CROSS group_carrier H)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[free_module_basis; FREE_MODULE; RESTRICTION_EXTENSION] THEN
    ASM_MESON_TAC[IN_CROSS];
    MATCH_MP_TAC RIGHT_COSET_ID THEN
    MESON_TAC[NORMAL_SUBGROUP_TENSOR_RELATIONS;
              NORMAL_SUBGROUP_OF_IMP_SUBSET]]);;

let PURE_TENSOR_ZERO = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        (!y. pure_tensor r ((G,e),(H,f)) (group_id G) y =
             group_id(FST(tensor_module r ((G,e),(H,f))))) /\
        (!x. pure_tensor r ((G,e),(H,f)) x (group_id H) =
             group_id(FST(tensor_module r ((G,e),(H,f)))))`,
  REPEAT STRIP_TAC THENL
   [ASM_CASES_TAC `(y:C) IN group_carrier H`;
    ASM_CASES_TAC `(x:B) IN group_carrier G`] THEN
  ASM_SIMP_TAC[PURE_TENSOR_NOT_IN_CARRIER; FST] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`; `(H:C group,f:A->C->C)`]
   MODULE_HOMOMORPHISM_PURE_TENSOR) THEN
  ASM_SIMP_TAC[FST; module_homomorphism; group_homomorphism]);;

let PURE_TENSOR_ZERO_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        (!y. pure_tensor r (M,N) (group_id(FST M)) y =
             group_id(FST(tensor_module r (M,N)))) /\
        (!x. pure_tensor r (M,N) x (group_id(FST N)) =
             group_id(FST(tensor_module r (M,N))))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; PURE_TENSOR_ZERO]);;

let PURE_TENSOR_INV = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> pure_tensor r (M,N) (group_inv (FST M) x) y =
                   group_inv (FST(tensor_module r (M,N)))
                             (pure_tensor r (M,N) x y)) /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> pure_tensor r (M,N) x (group_inv (FST N) y) =
                   group_inv (FST(tensor_module r (M,N)))
                             (pure_tensor r (M,N) x y))`,
  REPEAT GEN_TAC THEN
  STRIP_ASSUME_TAC(SPEC_ALL MODULE_HOMOMORPHISM_PURE_TENSOR) THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`x:B`; `y:C`] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `y:C`);
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`)] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THENL
   [DISCH_THEN(MP_TAC o SPEC `x:B`); DISCH_THEN(MP_TAC o SPEC `y:C`)] THEN
  ASM_REWRITE_TAC[]);;

let PURE_TENSOR_GROUP_SUM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> (!(k:K->bool) f y.
                FINITE {i | i IN k /\ ~(f i = group_id(FST M))} /\
                (!i. i IN k ==> f i IN group_carrier(FST M)) /\
                y IN group_carrier(FST N)
                ==> pure_tensor r (M,N) (group_sum (FST M) k f) y =
                    group_sum (FST(tensor_module r (M,N))) k
                              (\i. pure_tensor r (M,N) (f i) y)) /\
            (!(k:K->bool) x g.
                FINITE {i | i IN k /\ ~(g i = group_id(FST N))} /\
                x IN group_carrier(FST M) /\
                (!i. i IN k ==> g i IN group_carrier(FST N))
                ==> pure_tensor r (M,N) x (group_sum (FST N) k g) =
                    group_sum (FST(tensor_module r (M,N))) k
                              (\i. pure_tensor r (M,N) x (g i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
    MODULE_HOMOMORPHISM_PURE_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abelian_group(FST(M:B group#(A->B->B))) /\
    abelian_group(FST(N:C group#(A->C->C))) /\
    abelian_group(FST(tensor_module r (M,N)))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP; PAIR; MODULE_TENSOR_MODULE];
    ALL_TAC] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`FST(M:B group#(A->B->B))`;
      `FST(tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`;
      `\x:B. pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) x y`;
      `k:K->bool`; `f:K->B`] GROUP_SUM_HOMOMORPHIC_IMAGE);
    MP_TAC(ISPECL
     [`FST(N:C group#(A->C->C))`;
      `FST(tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`;
      `pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) x`;
      `k:K->bool`; `g:K->C`] GROUP_SUM_HOMOMORPHIC_IMAGE)] THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
  EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pure tensors span the tensor product, and they generate it as a       *)
(* group, since a scalar multiple of a pure tensor is a pure tensor          *)
(* (SUBGROUP_GENERATED_PURE_TENSOR). So module homomorphisms, and group      *)
(* homomorphisms, out of the tensor product are determined by their values   *)
(* on the pure tensors; a homomorphism that maps the pure tensors into a     *)
(* submodule of its target maps everything into it; and a submodule that     *)
(* contains the pure tensors is the whole tensor product                     *)
(* (TENSOR_MODULE_INDUCT). Hence already the pure tensors of the members of  *)
(* spanning sets of M and N span it (MODULE_SPAN_PURE_TENSOR_SPANNING).      *)
(* ------------------------------------------------------------------------- *)

let MODULE_SPAN_PURE_TENSOR = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        module_span r (tensor_module r ((G,e),(H,f)))
         {pure_tensor r ((G,e),(H,f)) x y | x,y |
          x IN group_carrier G /\ y IN group_carrier H} =
        group_carrier(FST(tensor_module r ((G,e),(H,f))))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{pure_tensor r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)) x y |
     x,y | x IN group_carrier G /\ y IN group_carrier H} =
    IMAGE (right_coset
            (FST(free_module r (group_carrier G CROSS group_carrier H)))
            (tensor_relations r ((G,e),(H,f))))
          (IMAGE (free_module_basis r (group_carrier G CROSS group_carrier H))
                 (group_carrier G CROSS group_carrier H))`
  SUBST1_TAC THENL
   [REWRITE_TAC[pure_tensor; EXTENSION; IN_IMAGE; IN_ELIM_THM;
                EXISTS_PAIR_THM; IN_CROSS] THEN SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CARRIER_TENSOR_MODULE] THEN REWRITE_TAC[tensor_module] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(free_module (r:A ring)
          (group_carrier(G:B group) CROSS group_carrier(H:C group)))`;
    `SND(free_module (r:A ring)
          (group_carrier(G:B group) CROSS group_carrier(H:C group)))`;
    `tensor_relations r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))`;
    `IMAGE (free_module_basis (r:A ring)
             (group_carrier(G:B group) CROSS group_carrier(H:C group)))
           (group_carrier G CROSS group_carrier H)`]
   MODULE_SPAN_QUOTIENT_MODULE) THEN
  REWRITE_TAC[PAIR; MODULE_FREE_MODULE; SUBMODULE_TENSOR_RELATIONS] THEN
  SIMP_TAC[SUBSET; FORALL_IN_IMAGE; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
  REWRITE_TAC[MODULE_SPAN_FREE_MODULE_BASIS]);;

let SUBGROUP_GENERATED_PURE_TENSOR = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        subgroup_generated (FST(tensor_module r (M,N)))
         {pure_tensor r (M,N) x y | x,y |
          x IN group_carrier(FST M) /\ y IN group_carrier(FST N)} =
        FST(tensor_module r (M,N))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBGROUP_GENERATED_EQ] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    `{pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) x y | x,y |
      x IN group_carrier(FST M) /\ y IN group_carrier(FST N)}`]
   (MODULE_VAR_RULE MODULE_SPAN_SCALAR_CLOSED_SUBGROUP)) THEN
  REWRITE_TAC[MODULE_TENSOR_MODULE;
              MODULE_VAR_RULE MODULE_SPAN_PURE_TENSOR] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o SYM)] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[PURE_TENSOR_IN_CARRIER] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `SND(M:B group#(A->B->B)) c x IN group_carrier(FST M)` THENL
   [MAP_EVERY EXISTS_TAC [`SND(M:B group#(A->B->B)) c x`; `y:C`] THEN
    ASM_SIMP_TAC[PURE_TENSOR_BILINEAR_GEN];
    MAP_EVERY EXISTS_TAC [`group_id(FST(M:B group#(A->B->B)))`; `y:C`] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
      `SND(M:B group#(A->B->B)) c x`; `y:C`] PURE_TENSOR_NOT_IN_CARRIER) THEN
    ASM_SIMP_TAC[PURE_TENSOR_BILINEAR_GEN; PURE_TENSOR_ZERO_GEN; GROUP_ID]]);;

let MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) h h'.
        module_homomorphism r (tensor_module r ((G,e),(H,f)),(P,g)) h /\
        module_homomorphism r (tensor_module r ((G,e),(H,f)),(P,g)) h' /\
        (!x y. x IN group_carrier G /\ y IN group_carrier H
               ==> h(pure_tensor r ((G,e),(H,f)) x y) =
                   h'(pure_tensor r ((G,e),(H,f)) x y))
        ==> !z. z IN group_carrier(FST(tensor_module r ((G,e),(H,f))))
                ==> h z = h' z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
    `SND(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
    `P:D group`; `g:A->D->D`;
    `h:((B#C->A)->bool)->D`; `h':((B#C->A)->bool)->D`;
    `{pure_tensor r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)) x y |
      x,y | x IN group_carrier G /\ y IN group_carrier H}`]
   MODULE_HOMOMORPHISMS_EQ_ON_SPAN) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_TENSOR_MODULE; MODULE_SPAN_PURE_TENSOR] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) h h'.
        module_homomorphism r (tensor_module r (M,N),P) h /\
        module_homomorphism r (tensor_module r (M,N),P) h' /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> h(pure_tensor r (M,N) x y) =
                   h'(pure_tensor r (M,N) x y))
        ==> !z. z IN group_carrier(FST(tensor_module r (M,N))) ==> h z = h' z`,
  REWRITE_TAC[FORALL_PAIR_THM; FST;
              MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE]);;

let MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_TENSOR_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
     (Q:E group#(A->E->E)) f g.
        module_homomorphism r
         (tensor_module r (tensor_module r (M,N),P),Q) f /\
        module_homomorphism r
         (tensor_module r (tensor_module r (M,N),P),Q) g /\
        (!x y z. x IN group_carrier(FST M) /\ y IN group_carrier(FST N) /\
                 z IN group_carrier(FST P)
                 ==> f(pure_tensor r (tensor_module r (M,N),P)
                        (pure_tensor r (M,N) x y) z) =
                     g(pure_tensor r (tensor_module r (M,N),P)
                        (pure_tensor r (M,N) x y) z))
        ==> !w. w IN group_carrier
                      (FST(tensor_module r (tensor_module r (M,N),P)))
                ==> f w = g w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC `Q:E group#(A->E->E)` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN X_GEN_TAC `z:D` THEN
  REWRITE_TAC[IMP_CONJ_ALT; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC `Q:E group#(A->E->E)` THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
  EXISTS_TAC
   `tensor_module r (tensor_module r (M:B group#(A->B->B),
                                      N:C group#(A->C->C)),
                     P:D group#(A->D->D))` THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PURE_TENSOR; MODULE_TENSOR_MODULE]);;

let GROUP_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (G:D group) t t'.
        group_homomorphism (FST(tensor_module r (M,N)),G) t /\
        group_homomorphism (FST(tensor_module r (M,N)),G) t' /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> t(pure_tensor r (M,N) x y) =
                   t'(pure_tensor r (M,N) x y))
        ==> !z. z IN group_carrier(FST(tensor_module r (M,N))) ==> t z = t' z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`FST(tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`;
    `G:D group`;
    `{pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) x y | x,y |
      x IN group_carrier(FST M) /\ y IN group_carrier(FST N)}`;
    `t:((B#C->A)->bool)->D`; `t':((B#C->A)->bool)->D`]
   GROUP_HOMOMORPHISMS_EQ_ON_GENERATORS) THEN
  ASM_SIMP_TAC[SUBGROUP_GENERATED_PURE_TENSOR] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_TENSOR_MODULE_INTO = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) h t.
        submodule r P t /\
        module_homomorphism r (tensor_module r (M,N),P) h /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> h(pure_tensor r (M,N) x y) IN t)
        ==> !z. z IN group_carrier(FST(tensor_module r (M,N))) ==> h z IN t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    `{pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) x y | x,y |
      x IN group_carrier(FST M) /\ y IN group_carrier(FST N)}`;
    `{z | z IN group_carrier(FST(tensor_module r
            (M:B group#(A->B->B),N:C group#(A->C->C)))) /\
          (h:((B#C->A)->bool)->D) z IN t}`]
   MODULE_SPAN_MINIMAL_GEN) THEN
  REWRITE_TAC[MODULE_VAR_RULE MODULE_SPAN_PURE_TENSOR] THEN
  ANTS_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(MODULE_VAR_RULE SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    EXISTS_TAC `P:D group#(A->D->D)` THEN
    ASM_REWRITE_TAC[MODULE_TENSOR_MODULE];
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let TENSOR_MODULE_INDUCT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) t.
        submodule r (tensor_module r (M,N)) t /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> pure_tensor r (M,N) x y IN t)
        ==> group_carrier(FST(tensor_module r (M,N))) SUBSET t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    `\z:(B#C->A)->bool. z`; `t:((B#C->A)->bool)->bool`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_INTO) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID]);;

let MODULE_SPAN_PURE_TENSOR_SPANNING = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) g1 g2.
        module r M /\ module r N /\
        g1 SUBSET group_carrier(FST M) /\
        module_span r M g1 = group_carrier(FST M) /\
        g2 SUBSET group_carrier(FST N) /\
        module_span r N g2 = group_carrier(FST N)
        ==> module_span r (tensor_module r (M,N))
              {pure_tensor r (M,N) x y | x IN g1 /\ y IN g2} =
            group_carrier(FST(tensor_module r (M,N)))`,
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; MODULE_SPAN_SUBSET_GEN] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:B. x IN g1 ==> x IN group_carrier(FST(M:B group#(A->B->B)))) /\
    (!y:C. y IN g2 ==> y IN group_carrier(FST(N:C group#(A->C->C)))) /\
    (!x. x IN group_carrier(FST M) ==> x IN module_span r M g1) /\
    (!y. y IN group_carrier(FST N) ==> y IN module_span r N g2)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `S = module_span r (tensor_module r (M:B group#(A->B->B),N))
          {pure_tensor r (M,N:C group#(A->C->C)) x y |
           x IN g1 /\ y IN g2}` THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
    MODULE_HOMOMORPHISM_PURE_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `submodule r (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))
      S`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN SIMP_TAC[SUBMODULE_MODULE_SPAN; MODULE_TENSOR_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN g1
        ==> IMAGE (pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) x)
                  (module_span r N g2) SUBSET S`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `N:C group#(A->C->C)`;
      `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
      `pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) x`;
      `g2:C->bool`] MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IMP_CONJ_ALT; FORALL_IN_IMAGE] THEN
    EXPAND_TAC "S" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MODULE_SPAN_INC_GEN THEN
    REWRITE_TAC[PURE_TENSOR_IN_CARRIER] THEN ASM SET_TAC[];
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE])] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST N)
        ==> IMAGE (\x. pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C))
                                   x y)
                  (module_span r M g1) SUBSET S`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `M:B group#(A->B->B)`;
      `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
      `\x. pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) x y`;
      `g1:B->bool`] MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN
    ASM_SIMP_TAC[SUBSET; IN_INTER; IMP_CONJ_ALT; FORALL_IN_IMAGE];
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE])] THEN
  MATCH_MP_TAC TENSOR_MODULE_INDUCT THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The universal property. A bilinear map b from M and N into P factors      *)
(* uniquely through the tensor product: there is a homomorphism h with       *)
(* h(x (x) y) = b x y, and any two such agree on the tensor product          *)
(* (TENSOR_MODULE_UNIVERSAL). tensor_lift r (M,N) P b is such a homomorphism *)
(* (TENSOR_LIFT), and every homomorphism h out of the tensor product with    *)
(* h(x (x) y) = b x y agrees with it on the carrier, with no hypothesis on   *)
(* the modules or on b (TENSOR_LIFT_UNIQUE); so the lift depends on b only   *)
(* through its values on the carriers, the lift of the pure tensor map       *)
(* itself is the identity, and a homomorphism h after the lift of b is the   *)
(* lift of (x,y) |-> h (b x y) (TENSOR_LIFT_COMPOSE). The lift is            *)
(* extensional on the carrier of the tensor product; and the tensor product, *)
(* the pure tensors and the lift depend on M and N only through their groups *)
(* and the scalars on the carriers (TENSOR_MODULE_SOURCE_EQ).                *)
(* ------------------------------------------------------------------------- *)

let TENSOR_MODULE_UNIVERSAL = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) b.
        module r (G,e) /\ module r (H,f) /\ module r (P,g) /\
        module_bilinear r ((G,e),(H,f),(P,g)) b
        ==> ?h. module_homomorphism r
                 (tensor_module r ((G,e),(H,f)),(P,g)) h /\
                (!x y. x IN group_carrier G /\ y IN group_carrier H
                       ==> h(pure_tensor r ((G,e),(H,f)) x y) = b x y) /\
                (!h'. module_homomorphism r
                        (tensor_module r ((G,e),(H,f)),(P,g)) h' /\
                      (!x y. x IN group_carrier G /\ y IN group_carrier H
                             ==> h'(pure_tensor r ((G,e),(H,f)) x y) =
                                 b x y)
                      ==> !z. z IN
                              group_carrier(FST(tensor_module r ((G,e),(H,f))))
                              ==> h' z = h z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [MODULE_BILINEAR]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `group_carrier(G:B group) CROSS group_carrier(H:C group)`;
    `P:D group`; `g:A->D->D`; `\i:B#C. (b:B->C->D) (FST i) (SND i)`]
   FREE_MODULE_UNIVERSAL) THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(B#C->A)->D`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `free_module (r:A ring)
      (group_carrier(G:B group) CROSS group_carrier(H:C group))`;
    `tensor_relations r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))`;
    `(P:D group,g:A->D->D)`; `k:(B#C->A)->D`]
   (MODULE_VAR_RULE QUOTIENT_MODULE_UNIVERSAL)) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; SUBMODULE_TENSOR_RELATIONS;
                  GSYM TENSOR_MODULE_PAIR] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[TENSOR_RELATIONS_PAIR] THEN
    SUBST1_TAC(SYM(ISPECL [`P:D group`; `g:A->D->D`] FST)) THEN
    MATCH_MP_TAC(MODULE_VAR_RULE MODULE_BILINEAR_RELATIONS_KERNEL) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    MATCH_MP_TAC MODULE_BILINEAR_EQ THEN EXISTS_TAC `b:B->C->D` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:((B#C->A)->bool)->D` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[pure_tensor; FST; FREE_MODULE_BASIS_IN_FREE_MODULE;
                 IN_CROSS];
    ALL_TAC] THEN
  X_GEN_TAC `h':((B#C->A)->bool)->D` THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE THEN
  MAP_EVERY EXISTS_TAC [`P:D group`; `g:A->D->D`] THEN
  ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[pure_tensor; FST; FREE_MODULE_BASIS_IN_FREE_MODULE; IN_CROSS]);;

let tensor_lift = new_definition
 `tensor_lift r (M:B group#(A->B->B),N:C group#(A->C->C))
              (P:D group#(A->D->D)) (b:B->C->D) =
        RESTRICTION (group_carrier(FST(tensor_module r (M,N))))
         (@h. module_homomorphism r (tensor_module r (M,N),P) h /\
              !x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                    ==> h(pure_tensor r (M,N) x y) = b x y)`;;

let TENSOR_LIFT_PAIR = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) b.
        tensor_lift r ((G,e),(H,f)) (P,g) b =
        RESTRICTION (group_carrier(FST(tensor_module r ((G,e),(H,f)))))
         (@h. module_homomorphism r (tensor_module r ((G,e),(H,f)),(P,g)) h /\
              !x y. x IN group_carrier G /\ y IN group_carrier H
                    ==> h(pure_tensor r ((G,e),(H,f)) x y) = b x y)`,
  REWRITE_TAC[tensor_lift]);;

let TENSOR_LIFT = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) b.
        module r (G,e) /\ module r (H,f) /\ module r (P,g) /\
        module_bilinear r ((G,e),(H,f),(P,g)) b
        ==> module_homomorphism r (tensor_module r ((G,e),(H,f)),(P,g))
                                (tensor_lift r ((G,e),(H,f)) (P,g) b) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier H
                   ==> tensor_lift r ((G,e),(H,f)) (P,g) b
                        (pure_tensor r ((G,e),(H,f)) x y) = b x y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SELECT_RULE o MATCH_MP (MESON[]
   `(?h:Z->W. P h /\ Q h /\ R h) ==> (?h. P h /\ Q h)`) o
   MATCH_MP TENSOR_MODULE_UNIVERSAL) THEN
  ASM_SIMP_TAC[tensor_lift; FST; MODULE_HOMOMORPHISM_RESTRICTION;
               MODULE_TENSOR_MODULE; RESTRICTION; PURE_TENSOR_BILINEAR]);;

let TENSOR_LIFT_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) b.
        module r M /\ module r N /\ module r P /\
        module_bilinear r (M,N,P) b
        ==> module_homomorphism r (tensor_module r (M,N),P)
                                (tensor_lift r (M,N) P b) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                   ==> tensor_lift r (M,N) P b (pure_tensor r (M,N) x y) =
                       b x y)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; TENSOR_LIFT]);;

let TENSOR_LIFT_IN_CARRIER = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) b w.
        module r M /\ module r N /\ module r P /\
        module_bilinear r (M,N,P) b /\
        w IN group_carrier(FST(tensor_module r (M,N)))
        ==> tensor_lift r (M,N) P b w IN group_carrier(FST P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `P:D group#(A->D->D)`; `b:B->C->D`] TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]);;

let TENSOR_LIFT_GROUP_ID = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) b.
        module r M /\ module r N /\ module r P /\
        module_bilinear r (M,N,P) b
        ==> tensor_lift r (M,N) P b (group_id(FST(tensor_module r (M,N)))) =
            group_id(FST P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `P:D group#(A->D->D)`; `b:B->C->D`] TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
  SIMP_TAC[group_homomorphism]);;

let TENSOR_LIFT_EXTENSIONAL = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) b.
        tensor_lift r (M,N) P b IN
        EXTENSIONAL (group_carrier(FST(tensor_module r (M,N))))`,
  REWRITE_TAC[FORALL_PAIR_THM; tensor_lift; RESTRICTION_IN_EXTENSIONAL]);;

let TENSOR_LIFT_UNIQUE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) b h.
        module_homomorphism r (tensor_module r (M,N),P) h /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> h(pure_tensor r (M,N) x y) = b x y)
        ==> !z. z IN group_carrier(FST(tensor_module r (M,N)))
                ==> h z = tensor_lift r (M,N) P b z`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `P:D group`; `g:A->D->D`; `b:B->C->D`; `h:((B#C->A)->bool)->D`] THEN
  STRIP_TAC THEN REWRITE_TAC[tensor_lift; FST] THEN
  W(fun (asl,w) -> let t = find_term is_select w in
                   ABBREV_TAC(mk_eq(mk_var("k",type_of t),t))) THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)),
      (P:D group,g:A->D->D)) k /\
    !x y. x IN group_carrier G /\ y IN group_carrier H
          ==> k(pure_tensor r ((G,e),(H,f)) x y) = (b:B->C->D) x y`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `h:((B#C->A)->bool)->D` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `P:D group`; `g:A->D->D`;
    `h:((B#C->A)->bool)->D`; `k:((B#C->A)->bool)->D`]
   MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE) THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let TENSOR_LIFT_EQ = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) b b'.
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> b' x y = b x y)
        ==> tensor_lift r (M,N) P b' = tensor_lift r (M,N) P b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tensor_lift] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[]);;

let TENSOR_LIFT_PURE_TENSOR = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) z.
        z IN group_carrier(FST(tensor_module r (M,N)))
        ==> tensor_lift r (M,N) (tensor_module r (M,N))
                        (pure_tensor r (M,N)) z = z`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    `pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    `\z:(B#C->A)->bool. z`] TENSOR_LIFT_UNIQUE) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN ASM_SIMP_TAC[]);;

let TENSOR_LIFT_COMPOSE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
     (Q:E group#(A->E->E)) b h.
        module r M /\ module r N /\ module r P /\
        module_bilinear r (M,N,P) b /\ module_homomorphism r (P,Q) h
        ==> !z. z IN group_carrier(FST(tensor_module r (M,N)))
                ==> h(tensor_lift r (M,N) P b z) =
                    tensor_lift r (M,N) Q (\x y. h(b x y)) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TENSOR_LIFT_UNIQUE THEN
  ASM_SIMP_TAC[TENSOR_LIFT_GEN] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
  EXISTS_TAC `P:D group#(A->D->D)` THEN
  ASM_SIMP_TAC[TENSOR_LIFT_GEN; ETA_AX]);;

let TENSOR_MODULE_SOURCE_EQ = prove
 (`!r (M:B group#(A->B->B)) M' (N:C group#(A->C->C)) N'.
        FST M' = FST M /\ FST N' = FST N /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
               ==> SND M' a x = SND M a x) /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier(FST N)
               ==> SND N' a y = SND N a y)
        ==> tensor_module r (M',N') = tensor_module r (M,N) /\
            pure_tensor r (M',N') = pure_tensor r (M,N) /\
            tensor_lift r (M',N') =
            (tensor_lift r (M,N)
             :D group#(A->D->D)->(B->C->D)->((B#C->A)->bool)->D)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `G':B group`; `e':A->B->B`;
    `H:C group`; `f:A->C->C`; `H':C group`; `f':A->C->C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `tensor_relations r ((G:B group,e':A->B->B),(H:C group,f':A->C->C)) =
    tensor_relations r ((G,e),(H,f))`
  ASSUME_TAC THENL
   [REWRITE_TAC[tensor_relations] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC MODULE_BILINEAR_RELATIONS_SOURCE_EQ THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[tensor_module; pure_tensor; FUN_EQ_THM;
                    FORALL_PAIR_THM; tensor_lift]]);;

(* ------------------------------------------------------------------------- *)
(* Recognizing a tensor product. Let b be bilinear from M and N into P and k *)
(* a homomorphism from P to the tensor product with k(b x y) = x (x) y. If k *)
(* is a right inverse of the lift of b, then the lift and k are mutually     *)
(* inverse isomorphisms (MODULE_ISOMORPHISMS_TENSOR_LIFT), and that is so    *)
(* when the values of b span P (MODULE_ISOMORPHISMS_TENSOR_LIFT_SPANNING).   *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISMS_TENSOR_LIFT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) b k.
        module r M /\ module r N /\ module r P /\
        module_bilinear r (M,N,P) b /\
        module_homomorphism r (P,tensor_module r (M,N)) k /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> k(b x y) = pure_tensor r (M,N) x y) /\
        (!z. z IN group_carrier(FST P) ==> tensor_lift r (M,N) P b (k z) = z)
        ==> module_isomorphisms r (tensor_module r (M,N),P)
                                  (tensor_lift r (M,N) P b,k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`; `b:B->C->D`] TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[module_isomorphisms] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))` THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
  EXISTS_TAC `P:D group#(A->D->D)` THEN ASM_REWRITE_TAC[ETA_AX]);;

let MODULE_ISOMORPHISMS_TENSOR_LIFT_SPANNING = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) b k.
        module r M /\ module r N /\ module r P /\
        module_bilinear r (M,N,P) b /\
        module_span r P
         {b x y | x,y | x IN group_carrier(FST M) /\
                        y IN group_carrier(FST N)} =
        group_carrier(FST P) /\
        module_homomorphism r (P,tensor_module r (M,N)) k /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> k(b x y) = pure_tensor r (M,N) x y)
        ==> module_isomorphisms r (tensor_module r (M,N),P)
                                  (tensor_lift r (M,N) P b,k)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 4 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "span") STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_TENSOR_LIFT THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`; `b:B->C->D`] TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "span" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(MODULE_VAR_RULE MODULE_HOMOMORPHISMS_EQ_ON_SPAN) THEN
  EXISTS_TAC `P:D group#(A->D->D)` THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; IMP_CONJ; FORALL_IN_GSPEC] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
  EXISTS_TAC `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Functoriality. Homomorphisms u from M to M' and v from N to N' induce     *)
(* tensor_module_map r (M,N) (M',N') u v, the homomorphism u (x) v that      *)
(* sends x (x) y to u x (x) v y; the target modules M' and N' need not be    *)
(* modules for that. It depends on u and v only through their values on the  *)
(* carriers, and it respects identities and composition; the lift of a       *)
(* bilinear map b after u (x) v is the lift of (x,y) |-> b (u x) (v y)       *)
(* (TENSOR_LIFT_MAP). So u (x) v is an isomorphism when u and v are, and     *)
(* tensor products of isomorphic modules are isomorphic. The composite of    *)
(* v (x) 1 and u (x) 1 is zero when v o u is zero, and u (x) v is surjective *)
(* when u and v are.                                                         *)
(* ------------------------------------------------------------------------- *)

let tensor_module_map = new_definition
 `tensor_module_map r (M:B group#(A->B->B),N:C group#(A->C->C))
                      (M':D group#(A->D->D),N':E group#(A->E->E))
                      (u:B->D) (v:C->E) =
        tensor_lift r (M,N) (tensor_module r (M',N'))
         (\x y. pure_tensor r (M',N') (u x) (v y))`;;

let TENSOR_MODULE_MAP_PAIR = prove
 (`!r G (e:A->B->B) H (f:A->C->C) G' (e':A->D->D) H' (f':A->E->E) u v.
        tensor_module_map r ((G,e),(H,f)) ((G',e'),(H',f')) u v =
        tensor_lift r ((G,e),(H,f)) (tensor_module r ((G',e'),(H',f')))
         (\x y. pure_tensor r ((G',e'),(H',f')) (u x) (v y))`,
  REWRITE_TAC[tensor_module_map]);;

let TENSOR_MODULE_MAP_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) u v.
        module r M /\ module r N /\
        module_homomorphism r (M,M') u /\ module_homomorphism r (N,N') v
        ==> module_homomorphism r
             (tensor_module r (M,N),tensor_module r (M',N'))
             (tensor_module_map r (M,N) (M',N') u v) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                   ==> tensor_module_map r (M,N) (M',N') u v
                        (pure_tensor r (M,N) x y) =
                       pure_tensor r (M',N') (u x) (v y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tensor_module_map] THEN
  MATCH_MP_TAC TENSOR_LIFT_GEN THEN ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
  MATCH_MP_TAC MODULE_BILINEAR_COMPOSE THEN
  ASM_MESON_TAC[MODULE_BILINEAR_PURE_TENSOR]);;

let TENSOR_MODULE_MAP = prove
 (`!r G (e:A->B->B) H (f:A->C->C) G' (e':A->D->D) H' (f':A->E->E) u v.
        module r (G,e) /\ module r (H,f) /\
        module_homomorphism r ((G,e),(G',e')) u /\
        module_homomorphism r ((H,f),(H',f')) v
        ==> module_homomorphism r
             (tensor_module r ((G,e),(H,f)),tensor_module r ((G',e'),(H',f')))
             (tensor_module_map r ((G,e),(H,f)) ((G',e'),(H',f')) u v) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier H
                   ==> tensor_module_map r ((G,e),(H,f)) ((G',e'),(H',f')) u v
                        (pure_tensor r ((G,e),(H,f)) x y) =
                       pure_tensor r ((G',e'),(H',f')) (u x) (v y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TENSOR_MODULE_MAP_GEN) THEN REWRITE_TAC[FST]);;

let TENSOR_MODULE_MAP_EQ = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) u u' v v'.
        (!x. x IN group_carrier(FST M) ==> u' x = u x) /\
        (!y. y IN group_carrier(FST N) ==> v' y = v y)
        ==> tensor_module_map r (M,N) (M',N') u' v' =
            tensor_module_map r (M,N) (M',N') u v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tensor_module_map] THEN
  MATCH_MP_TAC TENSOR_LIFT_EQ THEN ASM_SIMP_TAC[]);;

let TENSOR_MODULE_MAP_ID = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) z.
        z IN group_carrier(FST(tensor_module r (M,N)))
        ==> tensor_module_map r (M,N) (M,N) (\x. x) (\y. y) z = z`,
  SIMP_TAC[tensor_module_map; ETA_AX; TENSOR_LIFT_PURE_TENSOR]);;

let TENSOR_LIFT_MAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) (P:K group#(A->K->K))
     u v b.
        module r M /\ module r N /\ module r M' /\ module r N' /\
        module r P /\
        module_homomorphism r (M,M') u /\ module_homomorphism r (N,N') v /\
        module_bilinear r (M',N',P) b
        ==> !z. z IN group_carrier(FST(tensor_module r (M,N)))
                ==> tensor_lift r (M',N') P b
                     (tensor_module_map r (M,N) (M',N') u v z) =
                    tensor_lift r (M,N) P (\x y. b (u x) (v y)) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TENSOR_LIFT_UNIQUE THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th)
    with Failure _ -> ALL_TAC) THEN
  ASM_SIMP_TAC[TENSOR_LIFT_GEN; TENSOR_MODULE_MAP_GEN] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
  EXISTS_TAC
   `tensor_module r (M':D group#(A->D->D),N':E group#(A->E->E))` THEN
  ASM_SIMP_TAC[TENSOR_LIFT_GEN; TENSOR_MODULE_MAP_GEN; ETA_AX]);;

let TENSOR_MODULE_MAP_COMPOSE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E))
     (M'':K group#(A->K->K)) (N'':L group#(A->L->L)) u v u' v'.
        module r M /\ module r N /\ module r M' /\ module r N' /\
        module_homomorphism r (M,M') u /\ module_homomorphism r (N,N') v /\
        module_homomorphism r (M',M'') u' /\ module_homomorphism r (N',N'') v'
        ==> !z. z IN group_carrier(FST(tensor_module r (M,N)))
                ==> tensor_module_map r (M,N) (M'',N'') (u' o u) (v' o v) z =
                    tensor_module_map r (M',N') (M'',N'') u' v'
                     (tensor_module_map r (M,N) (M',N') u v z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC (BINDER_CONV o RAND_CONV o LAND_CONV o RATOR_CONV)
   [tensor_module_map] THEN
  CONV_TAC(BINDER_CONV(RAND_CONV SYM_CONV)) THEN
  MATCH_MP_TAC TENSOR_LIFT_UNIQUE THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th)
    with Failure _ -> ALL_TAC) THEN
  ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; o_THM] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
  EXISTS_TAC
   `tensor_module r (M':D group#(A->D->D),N':E group#(A->E->E))` THEN
  ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; ETA_AX]);;

let TENSOR_MODULE_MAP_COMPOSE_ZERO = prove
 (`!r G1 (e1:A->B->B) G2 (e2:A->C->C) G3 (e3:A->D->D) H (f:A->E->E) u v.
        module r (G1,e1) /\ module r (G2,e2) /\ module r (H,f) /\
        module_homomorphism r ((G1,e1),(G2,e2)) u /\
        module_homomorphism r ((G2,e2),(G3,e3)) v /\
        (!x. x IN group_carrier G1 ==> v(u x) = group_id G3)
        ==> !w. w IN group_carrier(FST(tensor_module r ((G1,e1),(H,f))))
                ==> tensor_module_map r ((G2,e2),(H,f)) ((G3,e3),(H,f))
                                      v (\z. z)
                     (tensor_module_map r ((G1,e1),(H,f)) ((G2,e2),(H,f))
                                        u (\z. z) w) =
                    group_id(FST(tensor_module r ((G3,e3),(H,f))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(REWRITE_RULE[FST]
          (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th))
    with Failure _ -> ALL_TAC) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC
   `tensor_module r ((G3:D group,e3:A->D->D),(H:E group,f:A->E->E))` THEN
  ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID; FST;
               MODULE_HOMOMORPHISM_ZERO; MODULE_TENSOR_MODULE;
               PURE_TENSOR_ZERO] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
  EXISTS_TAC
   `tensor_module r ((G2:C group,e2:A->C->C),(H:E group,f:A->E->E))` THEN
  ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID; ETA_AX]);;

let MODULE_ISOMORPHISM_TENSOR_MODULE_MAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) u v.
        module r M /\ module r N /\
        module_isomorphism r (M,M') u /\ module_isomorphism r (N,N') v
        ==> module_isomorphism r
             (tensor_module r (M,N),tensor_module r (M',N'))
             (tensor_module_map r (M,N) (M',N') u v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module r (M':D group#(A->D->D)) /\ module r (N':E group#(A->E->E))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE; MODULE_ISOMORPHISM_IMP_EPIMORPHISM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `v':E->C` STRIP_ASSUME_TAC o
    REWRITE_RULE[module_isomorphism; module_isomorphisms]) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `u':D->B` STRIP_ASSUME_TAC o
    REWRITE_RULE[module_isomorphism; module_isomorphisms]) THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th)
    with Failure _ -> ALL_TAC) THEN
  REWRITE_TAC[module_isomorphism; module_isomorphisms] THEN
  EXISTS_TAC
   `tensor_module_map (r:A ring) (M',N') (M,N) (u':D->B) (v':E->C)` THEN
  ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN] THEN CONJ_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THENL
   [EXISTS_TAC `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    EXISTS_TAC
     `tensor_module r (M':D group#(A->D->D),N':E group#(A->E->E))`] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; TENSOR_MODULE_MAP_GEN] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THENL
   [EXISTS_TAC `tensor_module r (M':D group#(A->D->D),N':E group#(A->E->E))`;
    EXISTS_TAC
     `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`] THEN
  ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; ETA_AX]);;

let ISOMORPHIC_TENSOR_MODULES = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)).
        module r M /\ module r N /\
        isomorphic_module r (M,M') /\ isomorphic_module r (N,N')
        ==> isomorphic_module r
             (tensor_module r (M,N),tensor_module r (M',N'))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `G':D group`; `e':A->D->D`; `H':E group`; `f':A->E->E`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `v:C->E` o
    GEN_REWRITE_RULE I [isomorphic_module]) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `u:B->D` o
    GEN_REWRITE_RULE I [isomorphic_module]) THEN
  REWRITE_TAC[isomorphic_module] THEN
  EXISTS_TAC
   `tensor_module_map r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))
                        ((G':D group,e':A->D->D),(H':E group,f':A->E->E))
                        (u:B->D) (v:C->E)` THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_TENSOR_MODULE_MAP THEN
  ASM_REWRITE_TAC[]);;

let MODULE_EPIMORPHISM_TENSOR_MODULE_MAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) u v.
        module r M /\ module r N /\
        module_epimorphism r (M,M') u /\ module_epimorphism r (N,N') v
        ==> module_epimorphism r
             (tensor_module r (M,N),tensor_module r (M',N'))
             (tensor_module_map r (M,N) (M',N') u v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[group_epimorphism] o
    GEN_REWRITE_RULE I [module_epimorphism])) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `M':D group#(A->D->D)`; `N':E group#(A->E->E)`; `u:B->D`; `v:C->E`]
   TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MODULE_EPIMORPHISM] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[group_image; SUBSET; FORALL_IN_IMAGE] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER);
    ALL_TAC] THEN
  MATCH_MP_TAC TENSOR_MODULE_INDUCT THEN CONJ_TAC THENL
   [MATCH_MP_TAC(MODULE_VAR_RULE SUBMODULE_GROUP_IMAGE) THEN
    ASM_REWRITE_TAC[MODULE_TENSOR_MODULE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x':D`; `y':E`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?x y. x IN group_carrier(FST(M:B group#(A->B->B))) /\
          y IN group_carrier(FST(N:C group#(A->C->C))) /\
          (u:B->D) x = x' /\ (v:C->E) y = y'`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_image; IN_IMAGE] THEN
  EXISTS_TAC
   `pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) x y` THEN
  ASM_SIMP_TAC[PURE_TENSOR_BILINEAR_GEN]);;

(* ------------------------------------------------------------------------- *)
(* The unit and the symmetry. The ring is a unit for the tensor product:     *)
(* a (x) x |-> a x is an isomorphism from r (x) M to M, with the inverse     *)
(* x |-> 1 (x) x. The swap x (x) y |-> y (x) x is an isomorphism from        *)
(* M (x) N to N (x) M; so M (x) r is isomorphic to M as well. The swaps      *)
(* carry u (x) 1 to 1 (x) u, so that one of the two is injective iff the     *)
(* other is.                                                                 *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_TENSOR_RING_MODULE = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> module_isomorphism r
             (tensor_module r (ring_module r,(G,e)),(G,e))
             (tensor_lift r (ring_module r,(G,e)) (G,e) e) /\
            module_isomorphism r ((G,e),tensor_module r (ring_module r,(G,e)))
                         (pure_tensor r (ring_module r,(G,e)) (ring_1 r))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_isomorphisms r
     (tensor_module r (ring_module r,(G:B group,e:A->B->B)),(G,e))
     (tensor_lift r (ring_module r,(G,e)) (G,e) e,
      pure_tensor r (ring_module r,(G,e)) (ring_1 r))`
  MP_TAC THENL [ALL_TAC; SIMP_TAC[MODULE_ISOMORPHISMS_ISOMORPHISM]] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module (r:A ring)`; `(G:B group,e:A->B->B)`]
    PURE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE; FST; SND] THEN
  STRIP_TAC THEN MATCH_MP_TAC MODULE_ISOMORPHISMS_TENSOR_LIFT THEN
  ASM_SIMP_TAC[MODULE_RING_MODULE; MODULE_BILINEAR_RING_MODULE; RING_MODULE;
               MODULE_HOMOMORPHISM_PURE_TENSOR; TENSOR_LIFT_GEN; RING_1;
               FST; SND] THEN
  CONJ_TAC THENL [ALL_TAC; MODULE_ASM_SIMP_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `pure_tensor r (ring_module r,(G:B group,e:A->B->B))
                (ring_mul r a (ring_1 r)) x` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_1];
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[RING_MUL_RID]]);;

let ISOMORPHIC_TENSOR_RING_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> isomorphic_module r (tensor_module r (ring_module r,M),M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[isomorphic_module] THEN
  MESON_TAC[MODULE_ISOMORPHISM_TENSOR_RING_MODULE]);;

let MODULE_ISOMORPHISM_TENSOR_SWAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> module_isomorphism r
             (tensor_module r (M,N),tensor_module r (N,M))
             (tensor_lift r (M,N) (tensor_module r (N,M))
                          (\x y. pure_tensor r (N,M) y x))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_IMP_ISOMORPHISM THEN
  EXISTS_TAC
   `tensor_lift r (N,M) (tensor_module r (M,N))
     (\y x. pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) x y)` THEN
  SUBGOAL_THEN
   `module_bilinear r (M,N,tensor_module r (N,M))
      (\x y. pure_tensor r (N:C group#(A->C->C),M:B group#(A->B->B)) y x) /\
    module_bilinear r (N,M,tensor_module r (M,N))
      (\y x. pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) x y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_BILINEAR_SWAP THEN
    ASM_SIMP_TAC[ETA_AX; MODULE_BILINEAR_PURE_TENSOR];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_TENSOR_LIFT THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_LIFT_GEN] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC `tensor_module r (N:C group#(A->C->C),M:B group#(A->B->B))` THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; MODULE_TENSOR_MODULE;
               TENSOR_LIFT_GEN] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
  EXISTS_TAC `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))` THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_LIFT_GEN; ETA_AX]);;

let ISOMORPHIC_TENSOR_MODULE_SYM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> isomorphic_module r (tensor_module r (M,N),tensor_module r (N,M))`,
  REWRITE_TAC[isomorphic_module] THEN
  SMT_TAC[MODULE_ISOMORPHISM_TENSOR_SWAP]);;

let ISOMORPHIC_TENSOR_RING_MODULE_RIGHT = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> isomorphic_module r (tensor_module r (M,ring_module r),M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r ((G:B group,e:A->B->B),ring_module r)`;
    `tensor_module r (ring_module r,(G:B group,e:A->B->B))`;
    `(G:B group,e:A->B->B)`] ISOMORPHIC_MODULE_TRANS) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ISOMORPHIC_TENSOR_RING_MODULE] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `(ring_additive_group r:A group,ring_mul r:A->A->A)`]
                ISOMORPHIC_TENSOR_MODULE_SYM) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN ASM_REWRITE_TAC[]);;

let TENSOR_MODULE_MAP_SWAP = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (N:D group#(A->D->D)) u.
        module r M1 /\ module r M2 /\ module r N /\
        module_homomorphism r (M1,M2) u
        ==> !w. w IN group_carrier(FST(tensor_module r (M1,N)))
                ==> tensor_lift r (M2,N) (tensor_module r (N,M2))
                      (\x y. pure_tensor r (N,M2) y x)
                      (tensor_module_map r (M1,N) (M2,N) u (\z. z) w) =
                    tensor_module_map r (N,M1) (N,M2) (\z. z) u
                      (tensor_lift r (M1,N) (tensor_module r (N,M1))
                         (\x y. pure_tensor r (N,M1) y x) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  SUBGOAL_THEN
   `module_bilinear r (M1,N,tensor_module r (N,M1))
      (\x y. pure_tensor r (N:D group#(A->D->D),M1:B group#(A->B->B)) y x) /\
    module_bilinear r (M2,N,tensor_module r (N,M2))
      (\x y. pure_tensor r (N:D group#(A->D->D),M2:C group#(A->C->C)) y x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_BILINEAR_SWAP THEN
    ASM_SIMP_TAC[ETA_AX; MODULE_BILINEAR_PURE_TENSOR];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC `tensor_module r (N:D group#(A->D->D),M2:C group#(A->C->C))` THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_LIFT_GEN; TENSOR_MODULE_MAP_GEN;
               MODULE_HOMOMORPHISM_ID] THEN
  CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THENL
   [EXISTS_TAC `tensor_module r (M2:C group#(A->C->C),N:D group#(A->D->D))`;
    EXISTS_TAC
     `tensor_module r (N:D group#(A->D->D),M1:B group#(A->B->B))`] THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_LIFT_GEN; TENSOR_MODULE_MAP_GEN;
               MODULE_HOMOMORPHISM_ID; ETA_AX]);;

let MODULE_MONOMORPHISM_TENSOR_MODULE_MAP_SWAP = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (N:D group#(A->D->D)) u.
        module r M1 /\ module r M2 /\ module r N /\
        module_homomorphism r (M1,M2) u
        ==> (module_monomorphism r
              (tensor_module r (M1,N),tensor_module r (M2,N))
              (tensor_module_map r (M1,N) (M2,N) u (\z. z)) <=>
             module_monomorphism r
              (tensor_module r (N,M1),tensor_module r (N,M2))
              (tensor_module_map r (N,M1) (N,M2) (\z. z) u))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`;
                 `N:D group#(A->D->D)`; `u:B->C`] TENSOR_MODULE_MAP_SWAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `M1:B group#(A->B->B)`; `N:D group#(A->D->D)`;
                 `M2:C group#(A->C->C)`; `N:D group#(A->D->D)`;
                 `u:B->C`; `\z:D. z`] TENSOR_MODULE_MAP_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `N:D group#(A->D->D)`; `M1:B group#(A->B->B)`;
                 `N:D group#(A->D->D)`; `M2:C group#(A->C->C)`;
                 `\z:D. z`; `u:B->C`] TENSOR_MODULE_MAP_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `M1:B group#(A->B->B)`; `N:D group#(A->D->D)`]
                MODULE_ISOMORPHISM_TENSOR_SWAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `M2:C group#(A->C->C)`; `N:D group#(A->D->D)`]
                MODULE_ISOMORPHISM_TENSOR_SWAP) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
  SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM; MODULE_TENSOR_MODULE] THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN
  MATCH_MP_TAC INJECTIVE_ON_COMMUTING_SQUARE THEN
  MAP_EVERY EXISTS_TAC
   [`tensor_lift r (M1,N) (tensor_module r (N,M1))
       (\x y. pure_tensor r (N:D group#(A->D->D),M1:B group#(A->B->B)) y x)`;
    `tensor_lift r (M2,N) (tensor_module r (N,M2))
       (\x y. pure_tensor r (N:D group#(A->D->D),M2:C group#(A->C->C)) y x)`;
    `group_carrier(FST(tensor_module r (M2:C group#(A->C->C),
                                        N:D group#(A->D->D))))`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Bilinear maps on a tensor product. If c z is bilinear on M and N for each *)
(* z in P, and linear in z, then (w,z) |-> (lift of c z)(w) is bilinear on   *)
(* M (x) N and P. The bilinearity of a family of linear maps with            *)
(* parameters, the equality of two bilinear maps and the associativity of a  *)
(* bilinear product can all be checked on pure tensors.                      *)
(* ------------------------------------------------------------------------- *)

let MODULE_BILINEAR_TENSOR_LIFT_PARAM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
     (Q:E group#(A->E->E)) c.
        module r M /\ module r N /\ module r P /\ module r Q /\
        (!z. z IN group_carrier(FST P) ==> module_bilinear r (M,N,Q) (c z)) /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> module_homomorphism r (P,Q) (\z. c z x y))
        ==> module_bilinear r (tensor_module r (M,N),P,Q)
                            (\w z. tensor_lift r (M,N) Q (c z) w)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(P:D group#(A->D->D)))
        ==> module_homomorphism r (tensor_module r (M,N),Q)
             (tensor_lift r (M:B group#(A->B->B),N:C group#(A->C->C))
                          (Q:E group#(A->E->E)) ((c:D->B->C->E) z)) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                   ==> tensor_lift r (M,N) Q (c z) (pure_tensor r (M,N) x y) =
                       c z x y)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TENSOR_LIFT_GEN THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[module_bilinear; ETA_AX] THEN
  SUBGOAL_THEN
   `(!z z'. z IN group_carrier(FST(P:D group#(A->D->D))) /\
            z' IN group_carrier(FST P)
            ==> !w. w IN group_carrier(FST(tensor_module r
                           (M:B group#(A->B->B),N:C group#(A->C->C))))
                    ==> tensor_lift r (M,N) (Q:E group#(A->E->E))
                         ((c:D->B->C->E) (group_mul (FST P) z z')) w =
                        group_mul (FST Q) (tensor_lift r (M,N) Q (c z) w)
                                          (tensor_lift r (M,N) Q (c z') w)) /\
    (!a z. a IN ring_carrier r /\ z IN group_carrier(FST(P:D group#(A->D->D)))
           ==> !w. w IN group_carrier(FST(tensor_module r
                          (M:B group#(A->B->B),N:C group#(A->C->C))))
                   ==> tensor_lift r (M,N) (Q:E group#(A->E->E))
                        ((c:D->B->C->E) (SND P a z)) w =
                       SND Q a (tensor_lift r (M,N) Q (c z) w))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
    EXISTS_TAC `Q:E group#(A->E->E)` THEN
    ASM_SIMP_TAC[GROUP_MUL; MODULE_SMUL_GEN; ETA_AX;
                 MODULE_HOMOMORPHISM_GROUP_MUL_GEN] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `Q:E group#(A->E->E)` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN; ETA_AX];
    X_GEN_TAC `w:(B#C->A)->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]]);;

let MODULE_BILINEAR_TENSOR_MODULE_PARAM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
     (Q:E group#(A->E->E)) (R:K group#(A->K->K)) c.
        module r P /\ module r Q /\ module r R /\
        (!u v. u IN group_carrier(FST P) /\ v IN group_carrier(FST Q)
               ==> module_homomorphism r (tensor_module r (M,N),R) (c u v)) /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> module_bilinear r (P,Q,R)
                    (\u v. c u v (pure_tensor r (M,N) x y)))
        ==> !w. w IN group_carrier(FST(tensor_module r (M,N)))
                ==> module_bilinear r (P,Q,R) (\u v. c u v w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:D group#(A->D->D)`] MODULE_SMUL_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `Q:E group#(A->E->E)`] MODULE_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_BILINEAR_GEN]) THEN
  SUBGOAL_THEN
   `!u v w. u IN group_carrier(FST(P:D group#(A->D->D))) /\
            v IN group_carrier(FST(Q:E group#(A->E->E))) /\
            w IN group_carrier(FST(tensor_module r
                   (M:B group#(A->B->B),N:C group#(A->C->C))))
            ==> (c:D->E->((B#C->A)->bool)->K) u v w IN
                group_carrier(FST(R:K group#(A->K->K)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`u:D`; `v:E`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  X_GEN_TAC `w:(B#C->A)->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[MODULE_BILINEAR_GEN] THEN ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(w:(B#C->A)->bool) IN group_carrier(FST(tensor_module r
      (M:B group#(A->B->B),N:C group#(A->C->C))))` THEN
  SPEC_TAC(`w:(B#C->A)->bool`,`w:(B#C->A)->bool`) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC `R:K group#(A->K->K)` THEN
  ASM_SIMP_TAC[GROUP_MUL; MODULE_HOMOMORPHISM_GROUP_MUL_GEN; ETA_AX] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    `R:K group#(A->K->K)`; `R:K group#(A->K->K)`]
   MODULE_HOMOMORPHISM_COMPOSE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN; ETA_AX]);;

let MODULE_BILINEAR_TENSOR_MODULE_EQ = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) (P:K group#(A->K->K)) f g.
        module_bilinear r
         (tensor_module r (M,N),tensor_module r (M',N'),P) f /\
        module_bilinear r
         (tensor_module r (M,N),tensor_module r (M',N'),P) g /\
        (!x y x' y'.
            x IN group_carrier(FST M) /\ y IN group_carrier(FST N) /\
            x' IN group_carrier(FST M') /\ y' IN group_carrier(FST N')
            ==> f (pure_tensor r (M,N) x y) (pure_tensor r (M',N') x' y') =
                g (pure_tensor r (M,N) x y) (pure_tensor r (M',N') x' y'))
        ==> !z w. z IN group_carrier(FST(tensor_module r (M,N))) /\
                  w IN group_carrier(FST(tensor_module r (M',N')))
                  ==> f z w = g z w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_bilinear] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  REWRITE_TAC[IMP_CONJ_ALT; RIGHT_FORALL_IMP_THM] THEN
  X_GEN_TAC `w:(D#E->A)->bool` THEN DISCH_THEN(LABEL_TAC "w") THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC `P:K group#(A->K->K)` THEN ASM_SIMP_TAC[] THEN
  REPEAT STRIP_TAC THEN REMOVE_THEN "w" MP_TAC THEN
  SPEC_TAC(`w:(D#E->A)->bool`,`w:(D#E->A)->bool`) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC `P:K group#(A->K->K)` THEN
  ASM_SIMP_TAC[PURE_TENSOR_IN_CARRIER; ETA_AX]);;

let MODULE_BILINEAR_TENSOR_MODULE_ASSOC = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) m.
        module_bilinear r
         (tensor_module r (M,N),tensor_module r (M,N),tensor_module r (M,N))
         m /\
        (!x y x' y' x'' y''.
            x IN group_carrier(FST M) /\ y IN group_carrier(FST N) /\
            x' IN group_carrier(FST M) /\ y' IN group_carrier(FST N) /\
            x'' IN group_carrier(FST M) /\ y'' IN group_carrier(FST N)
            ==> m (pure_tensor r (M,N) x y)
                  (m (pure_tensor r (M,N) x' y')
                     (pure_tensor r (M,N) x'' y'')) =
                m (m (pure_tensor r (M,N) x y)
                     (pure_tensor r (M,N) x' y'))
                  (pure_tensor r (M,N) x'' y''))
        ==> !u v w. u IN group_carrier(FST(tensor_module r (M,N))) /\
                    v IN group_carrier(FST(tensor_module r (M,N))) /\
                    w IN group_carrier(FST(tensor_module r (M,N)))
                    ==> m u (m v w) = m (m u v) w`,
  let lemma = prove
   (`!(b:P->Q->R) (f:S->P) w. (\x. b (f x) w) = (\z. b z w) o f`,
    REWRITE_TAC[FUN_EQ_THM; o_THM]) in
  let COMPOSE_TAC =
    GEN_REWRITE_TAC RAND_CONV [lemma; GSYM o_DEF] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))` THEN
    ASM_SIMP_TAC[PURE_TENSOR_IN_CARRIER; ETA_AX] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_bilinear]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [MODULE_BILINEAR_GEN]) THEN
  SUBGOAL_THEN
   `!x y x' y'. x IN group_carrier(FST(M:B group#(A->B->B))) /\
                y IN group_carrier(FST(N:C group#(A->C->C))) /\
                x' IN group_carrier(FST M) /\ y' IN group_carrier(FST N)
                ==> !w. w IN group_carrier(FST(tensor_module r (M,N)))
                        ==> m (pure_tensor r (M,N) x y)
                              (m (pure_tensor r (M,N) x' y') w) =
                            m (m (pure_tensor r (M,N) x y)
                                 (pure_tensor r (M,N) x' y')) w`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
    EXISTS_TAC `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))` THEN
    ASM_SIMP_TAC[PURE_TENSOR_IN_CARRIER; ETA_AX] THEN COMPOSE_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [MESON[]
   `(!(u:B) (v:C) (w:D). P u /\ Q v /\ R w ==> S u v w) <=>
    (!w. R w ==> !u v. P u /\ Q v ==> S u v w)`] THEN
  X_GEN_TAC `w:(B#C->A)->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULE_BILINEAR_TENSOR_MODULE_EQ THEN
  EXISTS_TAC `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))` THEN
  ASM_SIMP_TAC[module_bilinear; ETA_AX] THEN
  REPEAT STRIP_TAC THEN COMPOSE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Associativity. There is an isomorphism from (M (x) N) (x) P to            *)
(* M (x) (N (x) P) that sends (x (x) y) (x) z to x (x) (y (x) z). Each       *)
(* direction is the lift of a family of bilinear maps with a parameter, and  *)
(* the composites are the identity on pure tensors.                          *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_TENSOR_ASSOC = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)).
        module r M /\ module r N /\ module r P
        ==> ?h. module_isomorphism r
                 (tensor_module r (tensor_module r (M,N),P),
                  tensor_module r (M,tensor_module r (N,P))) h /\
                !x y z. x IN group_carrier(FST M) /\
                        y IN group_carrier(FST N) /\
                        z IN group_carrier(FST P)
                        ==> h(pure_tensor r (tensor_module r (M,N),P)
                                (pure_tensor r (M,N) x y) z) =
                            pure_tensor r (M,tensor_module r (N,P)) x
                                (pure_tensor r (N,P) y z)`,
  let tm1 =
   `tensor_module r
     (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)),
      P:D group#(A->D->D))`
  and tm2 =
   `tensor_module r
     (M:B group#(A->B->B),
      tensor_module r (N:C group#(A->C->C),P:D group#(A->D->D)))` in
  let HOMS_EQ_TAC tm =
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
    EXISTS_TAC tm THEN
    ASM_SIMP_TAC[TENSOR_LIFT_GEN; MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID;
                 PURE_TENSOR_BILINEAR_GEN; MODULE_HOMOMORPHISM_PURE_TENSOR]
  and COMPOSE_TAC tm =
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN EXISTS_TAC tm THEN
    ASM_SIMP_TAC[TENSOR_LIFT_GEN; MODULE_TENSOR_MODULE] THEN
    TRY(CONV_TAC(RAND_CONV ETA_CONV) THEN
        ASM_SIMP_TAC[TENSOR_LIFT_GEN; MODULE_TENSOR_MODULE]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!z. z IN group_carrier(FST P)
         ==> module_bilinear r
              (M,N,tensor_module r (M,tensor_module r (N,P)))
              (\x y. pure_tensor r
                      (M:B group#(A->B->B),
                       tensor_module r (N:C group#(A->C->C),
                                        P:D group#(A->D->D)))
                      x (pure_tensor r (N,P) y z))) /\
    (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
           ==> module_homomorphism r
                (P,tensor_module r (M,tensor_module r (N,P)))
                (\z. pure_tensor r (M,tensor_module r (N,P)) x
                       (pure_tensor r (N,P) y z))) /\
    (!x. x IN group_carrier(FST M)
         ==> module_bilinear r
              (N,P,tensor_module r (tensor_module r (M,N),P))
              (\y z. pure_tensor r (tensor_module r (M,N),P)
                       (pure_tensor r (M,N) x y) z)) /\
    (!y z. y IN group_carrier(FST N) /\ z IN group_carrier(FST P)
           ==> module_homomorphism r
                (M,tensor_module r (tensor_module r (M,N),P))
                (\x. pure_tensor r (tensor_module r (M,N),P)
                       (pure_tensor r (M,N) x y) z))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_BILINEAR_GEN; module_homomorphism;
                GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[PURE_TENSOR_BILINEAR_GEN; MODULE_TENSOR_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_bilinear r
     (tensor_module r (M,N),P,tensor_module r (M,tensor_module r (N,P)))
     (\w z. tensor_lift r (M,N)
             (tensor_module r (M,tensor_module r (N,P)))
             (\x y. pure_tensor r
                     (M:B group#(A->B->B),
                      tensor_module r (N:C group#(A->C->C),
                                       P:D group#(A->D->D)))
                     x (pure_tensor r (N,P) y z)) w) /\
    module_bilinear r
     (M,tensor_module r (N,P),tensor_module r (tensor_module r (M,N),P))
     (\x w. tensor_lift r (N,P)
             (tensor_module r (tensor_module r (M,N),P))
             (\y z. pure_tensor r
                     (tensor_module r (M:B group#(A->B->B),
                                       N:C group#(A->C->C)),
                      P:D group#(A->D->D))
                     (pure_tensor r (M,N) x y) z) w)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC MODULE_BILINEAR_SWAP] THEN
    MATCH_MP_TAC MODULE_BILINEAR_TENSOR_LIFT_PARAM THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE];
    ALL_TAC] THEN
  EXISTS_TAC
   `tensor_lift r (tensor_module r (M,N),P)
     (tensor_module r (M,tensor_module r (N,P)))
     (\w z. tensor_lift r (M,N)
             (tensor_module r (M,tensor_module r (N,P)))
             (\x y. pure_tensor r
                     (M:B group#(A->B->B),
                      tensor_module r (N:C group#(A->C->C),
                                       P:D group#(A->D->D)))
                     x (pure_tensor r (N,P) y z)) w)` THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TENSOR_LIFT_GEN; MODULE_TENSOR_MODULE;
                 PURE_TENSOR_BILINEAR_GEN];
    DISCH_TAC] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_IMP_ISOMORPHISM THEN
  EXISTS_TAC
   `tensor_lift r (M,tensor_module r (N,P))
     (tensor_module r (tensor_module r (M,N),P))
     (\x w. tensor_lift r (N,P)
             (tensor_module r (tensor_module r (M,N),P))
             (\y z. pure_tensor r
                     (tensor_module r (M:B group#(A->B->B),
                                       N:C group#(A->C->C)),
                      P:D group#(A->D->D))
                     (pure_tensor r (M,N) x y) z) w)` THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_TENSOR_LIFT THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_LIFT_GEN] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN X_GEN_TAC `z:D` THEN
    REWRITE_TAC[TAUT `a /\ b ==> c <=> b ==> a ==> c`;
                RIGHT_FORALL_IMP_THM] THEN
    DISCH_TAC THEN HOMS_EQ_TAC tm1 THEN COMPOSE_TAC tm2;
    HOMS_EQ_TAC tm2 THEN CONJ_TAC THENL
     [COMPOSE_TAC tm1;
      X_GEN_TAC `x:B` THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      DISCH_TAC THEN HOMS_EQ_TAC tm2 THEN CONJ_TAC THENL
       [COMPOSE_TAC tm1; ALL_TAC] THEN
      CONV_TAC(RAND_CONV ETA_CONV) THEN
      ASM_SIMP_TAC[TENSOR_LIFT_GEN; MODULE_TENSOR_MODULE;
                   MODULE_HOMOMORPHISM_PURE_TENSOR]]]);;

let ISOMORPHIC_TENSOR_MODULE_ASSOC = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)).
        module r M /\ module r N /\ module r P
        ==> isomorphic_module r
             (tensor_module r (tensor_module r (M,N),P),
              tensor_module r (M,tensor_module r (N,P)))`,
  REWRITE_TAC[isomorphic_module] THEN
  SMT_TAC[MODULE_ISOMORPHISM_TENSOR_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Binary products. Tensor products distribute over binary products of       *)
(* modules, in either factor: (M x N) (x) P is isomorphic to                 *)
(* (M (x) P) x (N (x) P), by the homomorphism that sends (x,y) (x) z to      *)
(* (x (x) z,y (x) z) (MODULE_ISOMORPHISM_TENSOR_PROD_MODULE).                *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_TENSOR_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)).
        module r M /\ module r N /\ module r P
        ==> module_isomorphism r
             (tensor_module r (prod_module M N,P),
              prod_module (tensor_module r (M,P)) (tensor_module r (N,P)))
             (tensor_lift r (prod_module M N,P)
                (prod_module (tensor_module r (M,P)) (tensor_module r (N,P)))
                (\w z. pure_tensor r (M,P) (FST w) z,
                       pure_tensor r (N,P) (SND w) z)) /\
            (!w z. w IN group_carrier(FST(prod_module M N)) /\
                   z IN group_carrier(FST P)
                   ==> tensor_lift r (prod_module M N,P)
                        (prod_module (tensor_module r (M,P))
                                     (tensor_module r (N,P)))
                        (\w z. pure_tensor r (M,P) (FST w) z,
                               pure_tensor r (N,P) (SND w) z)
                        (pure_tensor r (prod_module M N,P) w z) =
                       (pure_tensor r (M,P) (FST w) z,
                        pure_tensor r (N,P) (SND w) z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_bilinear r
     (prod_module M N,P,
      prod_module (tensor_module r (M,P)) (tensor_module r (N,P)))
     (\w z. pure_tensor r (M:B group#(A->B->B),P:D group#(A->D->D)) (FST w) z,
            pure_tensor r (N:C group#(A->C->C),P) (SND w) z)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_BILINEAR_GEN; PROD_MODULE; FORALL_PAIR_THM; IN_CROSS;
                FST; SND; PAIR_EQ] THEN
    ASM_SIMP_TAC[PURE_TENSOR_BILINEAR_GEN];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c /\ d ==> e <=> d ==> a /\ b /\ c ==> e`]
   TENSOR_LIFT_GEN)) THEN
  ASM_REWRITE_TAC[MODULE_PROD_MODULE; MODULE_TENSOR_MODULE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lift") ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_IMP_ISOMORPHISM THEN
  EXISTS_TAC
   `\w. group_mul
         (FST(tensor_module r
               (prod_module (M:B group#(A->B->B)) (N:C group#(A->C->C)),
                P:D group#(A->D->D))))
         (tensor_module_map r (M,P) (prod_module M N,P)
            (\x. x,group_id(FST N)) (\z. z) (FST w))
         (tensor_module_map r (N,P) (prod_module M N,P)
            (\y. group_id(FST M),y) (\z. z) (SND w))` THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
    (MODULE_VAR_RULE MODULE_HOMOMORPHISM_PROD_MODULE_INJECTIONS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `P:D group#(A->D->D)`;
    `prod_module (M:B group#(A->B->B)) (N:C group#(A->C->C))`;
    `P:D group#(A->D->D)`; `\x:B. x,group_id(FST(N:C group#(A->C->C)))`;
    `\z:D. z`] TENSOR_MODULE_MAP_GEN) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `N:C group#(A->C->C)`; `P:D group#(A->D->D)`;
    `prod_module (M:B group#(A->B->B)) (N:C group#(A->C->C))`;
    `P:D group#(A->D->D)`; `\y:C. group_id(FST(M:B group#(A->B->B))),y`;
    `\z:D. z`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_PROD_MODULE; MODULE_HOMOMORPHISM_ID] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_TENSOR_LIFT THEN
  ASM_SIMP_TAC[MODULE_PROD_MODULE; MODULE_TENSOR_MODULE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(MODULE_VAR_RULE MODULE_HOMOMORPHISM_PROD_MODULE_SUM) THEN
    REWRITE_TAC[MODULE_TENSOR_MODULE] THEN CONJ_TAC THEN
    CONV_TAC(RAND_CONV ETA_CONV) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; CONJUNCT1 PROD_MODULE; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:C`; `z:D`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `pure_tensor r
       (prod_module (M:B group#(A->B->B)) (N:C group#(A->C->C)),
        P:D group#(A->D->D))
       (group_mul (FST(prod_module M N))
         (x,group_id(FST N)) (group_id(FST M),y)) z` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[PURE_TENSOR_BILINEAR_GEN; MODULE_PROD_MODULE;
                   CONJUNCT1 PROD_MODULE; IN_CROSS; GROUP_ID];
      REWRITE_TAC[PROD_MODULE] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID]];
    ALL_TAC] THEN
  ABBREV_TAC
   `h = tensor_lift r (prod_module M N,P)
         (prod_module (tensor_module r (M,P)) (tensor_module r (N,P)))
         (\w z. pure_tensor r (M:B group#(A->B->B),P:D group#(A->D->D))
                  (FST w) z,
                pure_tensor r (N:C group#(A->C->C),P) (SND w) z)` THEN
  SUBGOAL_THEN
   `(!s. s IN group_carrier(FST(tensor_module r (M,P)))
         ==> h (tensor_module_map r (M:B group#(A->B->B),P:D group#(A->D->D))
                 (prod_module M (N:C group#(A->C->C)),P)
                 (\x. x,group_id(FST N)) (\z. z) s) =
             s,group_id(FST(tensor_module r (N,P)))) /\
    (!t. t IN group_carrier(FST(tensor_module r (N,P)))
         ==> h (tensor_module_map r (N,P) (prod_module M N,P)
                 (\y. group_id(FST M),y) (\z. z) t) =
             group_id(FST(tensor_module r (M,P))),t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
    EXISTS_TAC
     `prod_module
       (tensor_module r (M:B group#(A->B->B),P:D group#(A->D->D)))
       (tensor_module r (N:C group#(A->C->C),P))` THEN
    ASM_SIMP_TAC[TENSOR_LIFT_GEN; MODULE_PROD_MODULE; MODULE_TENSOR_MODULE;
                 CONJUNCT1 PROD_MODULE; IN_CROSS; GROUP_ID;
                 PURE_TENSOR_ZERO_GEN; MODULE_VAR_RULE
                  MODULE_HOMOMORPHISM_PROD_MODULE_INJECTIONS] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC
     `tensor_module r
       (prod_module (M:B group#(A->B->B)) (N:C group#(A->C->C)),
        P:D group#(A->D->D))` THEN
    ASM_SIMP_TAC[TENSOR_LIFT_GEN; MODULE_PROD_MODULE;
                 MODULE_TENSOR_MODULE] THEN
    CONV_TAC(RAND_CONV ETA_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "lift" (MP_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th)
    with Failure _ -> ALL_TAC) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; FORALL_PAIR_THM; CONJUNCT1 PROD_MODULE;
              IN_CROSS] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`s:(B#D->A)->bool`; `t:(C#D->A)->bool`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[PROD_MODULE] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID]);;

let ISOMORPHIC_TENSOR_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)).
        module r M /\ module r N /\ module r P
        ==> isomorphic_module r
             (tensor_module r (prod_module M N,P),
              prod_module (tensor_module r (M,P)) (tensor_module r (N,P)))`,
  REWRITE_TAC[isomorphic_module] THEN
  SMT_TAC[MODULE_ISOMORPHISM_TENSOR_PROD_MODULE]);;

let ISOMORPHIC_TENSOR_PROD_MODULE_RIGHT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)).
        module r M /\ module r N /\ module r P
        ==> isomorphic_module r
             (tensor_module r (M,prod_module N P),
              prod_module (tensor_module r (M,N)) (tensor_module r (M,P)))`,
  REPEAT STRIP_TAC THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `tensor_module r (prod_module (N:C group#(A->C->C)) (P:D group#(A->D->D)),
                     M:B group#(A->B->B))` THEN
  ASM_SIMP_TAC[ISOMORPHIC_TENSOR_MODULE_SYM; MODULE_PROD_MODULE] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module (tensor_module r (N:C group#(A->C->C),M:B group#(A->B->B)))
                (tensor_module r (P:D group#(A->D->D),M))` THEN
  ASM_SIMP_TAC[ISOMORPHIC_TENSOR_PROD_MODULE] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULES THEN
  ASM_SIMP_TAC[ISOMORPHIC_TENSOR_MODULE_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Direct sums. For a family N of modules indexed by k, the tensor product   *)
(* of M with the direct sum of the N i is isomorphic to the direct sum of    *)
(* the M (x) N i, by the homomorphism that sends x (x) y to the family of    *)
(* the x (x) y i (MODULE_ISOMORPHISM_TENSOR_SUM_MODULE); its inverse sends w *)
(* to the sum over i of the images of w i under 1 (x) (the injection of      *)
(* N i). So an element of the tensor product with the direct sum is zero     *)
(* when its image under 1 (x) (the projection to N i) is zero for all i in k *)
(* (TENSOR_SUM_MODULE_EQ_ID).                                                *)
(* ------------------------------------------------------------------------- *)

let MODULE_BILINEAR_TENSOR_SUM_MODULE = prove
 (`!r (M:B group#(A->B->B)) (k:K->bool) (N:K->C group#(A->C->C)).
        module_bilinear r
         (M,sum_module k N,sum_module k (\i. tensor_module r (M,N i)))
         (\x y. RESTRICTION k (\i. pure_tensor r (M,N i) x (y i)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULE_BILINEAR_GEN; SUM_MODULE; IN_ELIM_THM;
              RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; PURE_TENSOR_IN_CARRIER] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `i:K` THEN
    ASM_CASES_TAC `(i:K) IN k` THEN
    ASM_REWRITE_TAC[RESTRICTION; CONTRAPOS_THM] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[PURE_TENSOR_ZERO_GEN];
    SIMP_TAC[RESTRICTION; PURE_TENSOR_BILINEAR_GEN]]);;

let MODULE_ISOMORPHISM_TENSOR_SUM_MODULE = prove
 (`!r (M:B group#(A->B->B)) (k:K->bool) (N:K->C group#(A->C->C)).
        module r M /\ (!i. i IN k ==> module r (N i))
        ==> module_isomorphism r
             (tensor_module r (M,sum_module k N),
              sum_module k (\i. tensor_module r (M,N i)))
             (tensor_lift r (M,sum_module k N)
               (sum_module k (\i. tensor_module r (M,N i)))
               (\x y. RESTRICTION k (\i. pure_tensor r (M,N i) x (y i))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `k:K->bool`;
    `N:K->C group#(A->C->C)`] MODULE_BILINEAR_TENSOR_SUM_MODULE) THEN
  DISCH_THEN(LABEL_TAC "bil") THEN
  SUBGOAL_THEN
   `module r (sum_module k (N:K->C group#(A->C->C))) /\
    module r (sum_module k
               (\i. tensor_module r
                     (M:B group#(A->B->B),(N:K->C group#(A->C->C)) i)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_SUM_MODULE; MODULE_TENSOR_MODULE]; ALL_TAC] THEN
  ABBREV_TAC
   `inj = \i c. RESTRICTION k
                 (\j. if j = i then c
                      else group_id(FST((N:K->C group#(A->C->C)) j)))` THEN
  ABBREV_TAC
   `f = \i. tensor_module_map r
             (M:B group#(A->B->B),(N:K->C group#(A->C->C)) i)
             (M,sum_module k N) (\x. x) (inj i)` THEN
  SUBGOAL_THEN
   `(!i. i IN k
         ==> module_homomorphism r
              ((N:K->C group#(A->C->C)) i,sum_module k N) (inj i)) /\
    (!i x c. i IN k
             ==> RESTRICTION k
                  (\j. pure_tensor r (M:B group#(A->B->B),N j) x
                                     (inj i c j)) =
                 RESTRICTION k
                  (\j. if j = i then pure_tensor r (M,N i) x c
                       else group_id(FST(tensor_module r (M,N j)))))`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pinj")) THENL
   [EXPAND_TAC "inj" THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SUM_INJECTION] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[PURE_TENSOR_ZERO_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> module_homomorphism r
             (tensor_module r
               (M:B group#(A->B->B),(N:K->C group#(A->C->C)) i),
              tensor_module r (M,sum_module k N))
             (f i) /\
            (!x c. x IN group_carrier(FST M) /\ c IN group_carrier(FST(N i))
                   ==> f i (pure_tensor r (M,N i) x c) =
                       pure_tensor r (M,sum_module k N) x (inj i c))`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  ABBREV_TAC
   `g = \w. group_sum
             (FST(tensor_module r
                   (M:B group#(A->B->B),
                    sum_module k (N:K->C group#(A->C->C))))) k
             (\i. (f:K->((B#C->A)->bool)->(B#(K->C)->A)->bool) i (w i))` THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (sum_module k
       (\i. tensor_module r
             (M:B group#(A->B->B),(N:K->C group#(A->C->C)) i)),
      tensor_module r (M,sum_module k N))
     (g:(K->(B#C->A)->bool)->(B#(K->C)->A)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN
    MATCH_MP_TAC(MODULE_VAR_RULE MODULE_HOMOMORPHISM_GROUP_SUM) THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i w. i IN k /\
          w IN group_carrier
                (FST(tensor_module r
                  (M:B group#(A->B->B),(N:K->C group#(A->C->C)) i)))
          ==> (g:(K->(B#C->A)->bool)->(B#(K->C)->A)->bool)
               (RESTRICTION k
                 (\j. if j = i then w
                      else group_id(FST(tensor_module r (M,N j))))) =
              (f:K->((B#C->A)->bool)->(B#(K->C)->A)->bool) i w`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum
       (FST(tensor_module r
             (M:B group#(A->B->B),sum_module k (N:K->C group#(A->C->C)))))
       k
       (\j. if j = i
            then (f:K->((B#C->A)->bool)->(B#(K->C)->A)->bool) i w
            else group_id(FST(tensor_module r (M,sum_module k N))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
      EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[GROUP_SUM_DELTA] THEN
      ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_IMP_ISOMORPHISM THEN
  EXISTS_TAC `g:(K->(B#C->A)->bool)->(B#(K->C)->A)->bool` THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_TENSOR_LIFT THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM; IMP_CONJ] THEN
    DISCH_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_SUM_MODULE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`;
      `tensor_module r
        (M:B group#(A->B->B),sum_module k (N:K->C group#(A->C->C)))`] THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PURE_TENSOR; ETA_AX] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `sum_module k
         (\i. tensor_module r
               (M:B group#(A->B->B),(N:K->C group#(A->C->C)) i))` THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "bil" (MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [module_bilinear]) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`i:K`; `c:C`] THEN STRIP_TAC THEN
      USE_THEN "pinj" (MP_TAC o SPECL [`i:K`; `x:B`; `c:C`]) THEN
      EXPAND_TAC "inj" THEN ASM_SIMP_TAC[PURE_TENSOR_IN_CARRIER] THEN
      DISCH_THEN(K ALL_TAC) THEN EXPAND_TAC "inj" THEN REWRITE_TAC[]];
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_SUM_MODULE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`;
      `sum_module k
        (\i. tensor_module r
              (M:B group#(A->B->B),(N:K->C group#(A->C->C)) i))`] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r
         (M:B group#(A->B->B),sum_module k (N:K->C group#(A->C->C)))` THEN
      ASM_SIMP_TAC[TENSOR_LIFT_GEN; ETA_AX];
      ALL_TAC] THEN
    X_GEN_TAC `i:K` THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
    EXISTS_TAC
     `sum_module k
       (\i. tensor_module r
             (M:B group#(A->B->B),(N:K->C group#(A->C->C)) i))` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SUM_INJECTION; MODULE_TENSOR_MODULE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r
         (M:B group#(A->B->B),sum_module k (N:K->C group#(A->C->C)))` THEN
      ASM_SIMP_TAC[TENSOR_LIFT_GEN; ETA_AX];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:C`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(inj:K->C->K->C) i y IN
        group_carrier(FST(sum_module k (N:K->C group#(A->C->C))))`
      ASSUME_TAC THENL
       [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[TENSOR_LIFT_GEN]]]);;

let TENSOR_SUM_MODULE_EQ_ID = prove
 (`!r (M:B group#(A->B->B)) (k:K->bool) (N:K->C group#(A->C->C)) z.
        module r M /\ (!i. i IN k ==> module r (N i)) /\
        z IN group_carrier(FST(tensor_module r (M,sum_module k N))) /\
        (!i. i IN k
             ==> tensor_module_map r (M,sum_module k N) (M,N i)
                                     (\x. x) (\y. y i) z =
                 group_id(FST(tensor_module r (M,N i))))
        ==> z = group_id(FST(tensor_module r (M,sum_module k N)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tensor_module_map] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `k:K->bool`;
    `N:K->C group#(A->C->C)`] MODULE_ISOMORPHISM_TENSOR_SUM_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "car" o SPEC `z:(B#(K->C)->A)->bool` o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) MATCH_MP_TAC) THEN
  REMOVE_THEN "car" MP_TAC THEN
  ASM_REWRITE_TAC[SUM_MODULE; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`;
    `sum_module k (N:K->C group#(A->C->C))`;
    `sum_module k
      (\i. tensor_module r
            (M:B group#(A->B->B),(N:K->C group#(A->C->C)) i))`;
    `tensor_module r (M:B group#(A->B->B),(N:K->C group#(A->C->C)) i)`;
    `\x y. RESTRICTION k
            (\i. pure_tensor r
                  (M:B group#(A->B->B),(N:K->C group#(A->C->C)) i)
                  x (y i))`;
    `\w:K->(B#C->A)->bool. w i`] TENSOR_LIFT_COMPOSE) THEN
  ASM_SIMP_TAC[MODULE_SUM_MODULE; MODULE_TENSOR_MODULE; RESTRICTION;
               MODULE_BILINEAR_TENSOR_SUM_MODULE;
               REWRITE_RULE[] (ISPECL
                [`r:A ring`; `k:K->bool`;
                 `\i. tensor_module r
                       (M:B group#(A->B->B),(N:K->C group#(A->C->C)) i)`]
                MODULE_HOMOMORPHISM_SUM_PROJECTION)]);;

(* ------------------------------------------------------------------------- *)
(* Free modules. free_module r k (x) free_module r l is isomorphic to        *)
(* free_module r (k CROSS l), by x (x) y |-> ((i,j) |-> x_i y_j), with the   *)
(* inverse that sends the basis vector at (i,j) to e_i (x) e_j. So the pure  *)
(* tensors of the members of two bases form a basis, and over a nontrivial   *)
(* ring distinct pairs give distinct pure tensors                            *)
(* (MODULE_BASIS_TENSOR_MODULE); a tensor product of finite free modules is  *)
(* finite free, and over a nontrivial ring its dimension is the product of   *)
(* the dimensions. For any module N, x (x) y |-> (i |-> y_i x) is an         *)
(* isomorphism from N (x) free_module r k to the direct sum of copies of N   *)
(* indexed by k, with the inverse w |-> sum_i w_i (x) e_i.                   *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_TENSOR_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool) (l:L->bool).
        module_isomorphism r
         (tensor_module r (free_module r k,free_module r l),
          free_module r (k CROSS l))
         (tensor_lift r (free_module r k,free_module r l)
                      (free_module r (k CROSS l))
            (\x y. RESTRICTION (k CROSS l)
                    (\p. ring_mul r (x(FST p)) (y(SND p)))))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(k:K->bool) CROSS (l:L->bool)`;
    `tensor_module r (free_module (r:A ring) (k:K->bool),
                      free_module r (l:L->bool))`;
    `\q. pure_tensor r (free_module (r:A ring) (k:K->bool),
                        free_module r (l:L->bool))
          (free_module_basis r k (FST q)) (free_module_basis r l (SND q))`]
   (MODULE_VAR_RULE FREE_MODULE_UNIVERSAL)) THEN
  REWRITE_TAC[MODULE_TENSOR_MODULE; FORALL_PAIR_THM; IN_CROSS;
              PURE_TENSOR_IN_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(K#L->A)->((K->A)#(L->A)->A)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_IMP_ISOMORPHISM THEN
  EXISTS_TAC `s:(K#L->A)->((K->A)#(L->A)->A)->bool` THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_TENSOR_LIFT THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; MODULE_BILINEAR_FREE_MODULE_CROSS] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `l:L->bool`]
    MODULE_BILINEAR_FREE_MODULE_CROSS) THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                 `free_module (r:A ring) (l:L->bool)`]
    MODULE_HOMOMORPHISM_PURE_TENSOR) THEN
  REWRITE_TAC[MODULE_FREE_MODULE; module_bilinear] THEN
  STRIP_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `!i y. i IN k /\ y IN group_carrier(FST(free_module r (l:L->bool)))
            ==> (s:(K#L->A)->((K->A)#(L->A)->A)->bool)
                 (RESTRICTION (k CROSS l)
                   (\p. ring_mul r (free_module_basis r k i (FST p))
                                   (y(SND p)))) =
                pure_tensor r (free_module r k,free_module r l)
                 (free_module_basis r k i) y`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      DISCH_TAC;
      ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN X_GEN_TAC `y:L->A` THEN
      REWRITE_TAC[IMP_CONJ_ALT; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_FREE_MODULE THEN
    EXISTS_TAC
     `tensor_module r (free_module (r:A ring) (k:K->bool),
                       free_module r (l:L->bool))` THEN
    ASM_SIMP_TAC[ETA_AX; FREE_MODULE_BASIS_CROSS;
                 FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool))` THEN
    ASM_SIMP_TAC[ETA_AX; FREE_MODULE_BASIS_IN_FREE_MODULE];
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_FREE_MODULE THEN
    EXISTS_TAC `free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool))` THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_ID; FORALL_PAIR_THM; IN_CROSS] THEN
    ASM_SIMP_TAC[TENSOR_LIFT_GEN; MODULE_FREE_MODULE;
                 MODULE_BILINEAR_FREE_MODULE_CROSS;
                 FREE_MODULE_BASIS_IN_FREE_MODULE;
                 FREE_MODULE_BASIS_CROSS] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC
     `tensor_module r (free_module (r:A ring) (k:K->bool),
                       free_module r (l:L->bool))` THEN
    ASM_SIMP_TAC[ETA_AX; TENSOR_LIFT_GEN; MODULE_FREE_MODULE;
                 MODULE_BILINEAR_FREE_MODULE_CROSS]]);;

let ISOMORPHIC_TENSOR_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool) (l:L->bool).
        isomorphic_module r
         (tensor_module r (free_module r k,free_module r l),
          free_module r (k CROSS l))`,
  REWRITE_TAC[isomorphic_module] THEN
  SMT_TAC[MODULE_ISOMORPHISM_TENSOR_FREE_MODULE]);;

let MODULE_BASIS_TENSOR_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) b c.
        module r M /\ module r N /\ module_basis r M b /\ module_basis r N c
        ==> module_basis r (tensor_module r (M,N))
             {pure_tensor r (M,N) x y | x IN b /\ y IN c} /\
            (~trivial_ring r
             ==> !x y x' y'.
                    x IN b /\ y IN c /\ x' IN b /\ y' IN c /\
                    pure_tensor r (M,N) x y = pure_tensor r (M,N) x' y'
                    ==> x = x' /\ y = y')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `c:C->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `v = \d:C->A. group_sum (FST(N:C group#(A->C->C))) c
                           (\y. SND N (d y) y)` THEN
  ABBREV_TAC
   `u = \d:B->A. group_sum (FST(M:B group#(A->B->B))) b
                           (\x. SND M (d x) x)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(b:B->bool) SUBSET group_carrier(FST(M:B group#(A->B->B))) /\
    (c:C->bool) SUBSET group_carrier(FST(N:C group#(A->C->C)))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_BASIS_IMP_SUBSET; PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN b ==> (u:(B->A)->B) (free_module_basis r b x) = x) /\
    (!y. y IN c ==> (v:(C->A)->C) (free_module_basis r c y) = y)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "v"] THEN REWRITE_TAC[] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MODULE_VAR_RULE GROUP_SUM_FREE_MODULE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `c:C->bool`]
    MODULE_ISOMORPHISM_TENSOR_FREE_MODULE) THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(B#C->A)->((B->A)#(C->A)->A)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "tl") (K ALL_TAC)))) THEN
  ABBREV_TAC
   `q = tensor_module_map r (free_module r b,free_module r c)
          (M:B group#(A->B->B),N:C group#(A->C->C))
          (u:(B->A)->B) (v:(C->A)->C) o
        (t:(B#C->A)->((B->A)#(C->A)->A)->bool)` THEN
  SUBGOAL_THEN
   `module_isomorphism r
     (free_module (r:A ring) ((b:B->bool) CROSS (c:C->bool)),
      tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))
     (q:(B#C->A)->(B#C->A)->bool)`
  (LABEL_TAC "qi") THENL
   [EXPAND_TAC "q" THEN MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tensor_module r (free_module (r:A ring) (b:B->bool),
                                 free_module r (c:C->bool))` THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_TENSOR_MODULE_MAP; MODULE_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN b /\ y IN c
          ==> (q:(B#C->A)->(B#C->A)->bool)
                (free_module_basis r ((b:B->bool) CROSS (c:C->bool)) (x,y)) =
              pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) x y`
  (LABEL_TAC "qv") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "q" THEN REWRITE_TAC[o_THM] THEN
    REMOVE_THEN "tl" (MP_TAC o SPEC
     `pure_tensor r (free_module (r:A ring) (b:B->bool),
                     free_module r (c:C->bool))
        (free_module_basis r b x) (free_module_basis r c y)`) THEN
    SIMP_TAC[PURE_TENSOR_IN_CARRIER; FREE_MODULE_BASIS_IN_FREE_MODULE;
             TENSOR_LIFT_GEN; MODULE_FREE_MODULE; FREE_MODULE_BASIS_CROSS;
             MODULE_BILINEAR_FREE_MODULE_CROSS] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_FREE_MODULE;
                 MODULE_ISOMORPHISM_IMP_HOMOMORPHISM;
                 FREE_MODULE_BASIS_IN_FREE_MODULE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `{pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) x y |
       x IN b /\ y IN c} =
      IMAGE (q:(B#C->A)->(B#C->A)->bool)
            (IMAGE (free_module_basis (r:A ring)
                      ((b:B->bool) CROSS (c:C->bool))) (b CROSS c))`
    SUBST1_TAC THENL
     [REMOVE_THEN "qv" MP_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM;
                  IN_CROSS] THEN
      MESON_TAC[];
      MATCH_MP_TAC MODULE_BASIS_ISOMORPHIC_IMAGE_GEN THEN
      EXISTS_TAC `free_module (r:A ring) ((b:B->bool) CROSS (c:C->bool))` THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE; MODULE_BASIS_FREE_MODULE]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:C`; `x':B`; `y':C`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B,(y:C)) = (x',y')`
   (fun th -> REWRITE_TAC[REWRITE_RULE[PAIR_EQ] th]) THEN
  MATCH_MP_TAC FREE_MODULE_BASIS_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `(b:B->bool) CROSS (c:C->bool)`] THEN
  ASM_REWRITE_TAC[IN_CROSS] THEN
  USE_THEN "qi"
   (MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_CROSS]);;

let FINITE_FREE_MODULE_TENSOR_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\
        finite_free_module r M /\ finite_free_module r N
        ==> finite_free_module r (tensor_module r (M,N))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_free_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)
                    (X_CHOOSE_THEN `c:C->bool` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC
   `{pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) x y |
     x IN b /\ y IN c}` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `b:B->bool`; `c:C->bool`] MODULE_BASIS_TENSOR_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[]);;

let MODULE_DIMENSION_TENSOR_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        ~trivial_ring r /\ module r M /\ module r N /\
        finite_free_module r M /\ finite_free_module r N
        ==> module_dimension r (tensor_module r (M,N)) =
            module_dimension r M * module_dimension r N`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_free_module; TRIVIAL_RING_10] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN `c:C->bool` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    ISOMORPHIC_MODULE_FREE_MODULE_BASIS) THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `c:C->bool`]
    ISOMORPHIC_MODULE_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `isomorphic_module r
     (free_module r ((b:B->bool) CROSS (c:C->bool)),
      tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [ISOMORPHIC_MODULE_TRANS_TAC
     `tensor_module r (free_module (r:A ring) (b:B->bool),
                       free_module r (c:C->bool))` THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
      REWRITE_TAC[ISOMORPHIC_TENSOR_FREE_MODULE];
      MATCH_MP_TAC ISOMORPHIC_TENSOR_MODULES THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `c:C->bool`]
    MODULE_DIMENSION_ISOMORPHIC_FREE_MODULE) THEN
  ASM_REWRITE_TAC[TRIVIAL_RING_10] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    MODULE_DIMENSION_ISOMORPHIC_FREE_MODULE) THEN
  ASM_REWRITE_TAC[TRIVIAL_RING_10] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    `(b:B->bool) CROSS (c:C->bool)`]
   MODULE_DIMENSION_ISOMORPHIC_FREE_MODULE) THEN
  ASM_SIMP_TAC[TRIVIAL_RING_10; MODULE_TENSOR_MODULE; FINITE_CROSS;
               CARD_CROSS]);;

let MODULE_ISOMORPHISM_TENSOR_FREE_MODULE_SUM_MODULE = prove
 (`!r (N:B group#(A->B->B)) (k:K->bool).
        module r N
        ==> module_isomorphism r
             (tensor_module r (N,free_module r k),sum_module k (\i. N))
             (tensor_lift r (N,free_module r k) (sum_module k (\i. N))
                (\x y. RESTRICTION k (\i. SND N (y i) x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:B group#(A->B->B)`; `k:K->bool`]
                MODULE_BILINEAR_FREE_MODULE_SUM_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `N:B group#(A->B->B)`; `free_module (r:A ring) (k:K->bool)`;
    `sum_module (k:K->bool) (\i. N:B group#(A->B->B))`;
    `\x y. RESTRICTION (k:K->bool)
             (\i. SND (N:B group#(A->B->B)) ((y:K->A) i) (x:B))`]
   TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_SUM_MODULE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:K->bool`; `\i:K. (N:B group#(A->B->B))`;
    `tensor_module r (N:B group#(A->B->B),free_module (r:A ring) (k:K->bool))`;
    `\(i:K) (x:B). pure_tensor (r:A ring)
                   (N:B group#(A->B->B),free_module r k) x
                   (free_module_basis r k i)`]
   (MODULE_VAR_RULE MODULE_HOMOMORPHISM_GROUP_SUM)) THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_PURE_TENSOR;
               MODULE_FREE_MODULE; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_IMP_ISOMORPHISM THEN
  EXISTS_TAC
   `\w:K->B. group_sum (FST(tensor_module r (N:B group#(A->B->B),
                                             free_module (r:A ring)
                                               (k:K->bool))))
                       k (\i. pure_tensor r (N,free_module r k) (w i)
                                            (free_module_basis r k i))` THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_TENSOR_LIFT THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_SUM_MODULE] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:K->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:K->bool`;
      `tensor_module r (N:B group#(A->B->B),
                        free_module (r:A ring) (k:K->bool))`;
      `pure_tensor r (N:B group#(A->B->B),free_module (r:A ring) (k:K->bool))
                     x`;
      `y:K->A`]
     (MODULE_VAR_RULE MODULE_HOMOMORPHISM_FREE_MODULE_EXPANSION)) THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_PURE_TENSOR;
                 MODULE_FREE_MODULE] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; PURE_TENSOR_BILINEAR_GEN; MODULE_FREE_MODULE;
                 FREE_MODULE_BASIS_IN_FREE_MODULE; FREE_MODULE_COORDINATE];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_SUM_MODULE THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `sum_module (k:K->bool) (\i. N:B group#(A->B->B))`] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `tensor_module r (N:B group#(A->B->B),
                                 free_module (r:A ring) (k:K->bool))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `x:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_sum (FST(tensor_module r (N:B group#(A->B->B),
                                    free_module (r:A ring) (k:K->bool)))) k
      (\j. pure_tensor r (N,free_module r k)
            (RESTRICTION k (\j. if j = i then x else group_id(FST N)) j)
            (free_module_basis r k j)) =
    pure_tensor r (N,free_module r k) x (free_module_basis r k i)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_sum (FST(tensor_module r (N:B group#(A->B->B),
                                      free_module (r:A ring) (k:K->bool)))) k
        (\j:K. if j = i
               then pure_tensor r (N,free_module r k) x
                                  (free_module_basis r k i)
               else group_id(FST(tensor_module r (N,free_module r k))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[PURE_TENSOR_ZERO_GEN; MODULE_FREE_MODULE;
                   FREE_MODULE_BASIS_IN_FREE_MODULE];
      ASM_SIMP_TAC[GROUP_SUM_DELTA; PURE_TENSOR_IN_CARRIER]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; free_module_basis] THEN
  X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  COND_CASES_TAC THEN MODULE_NORM_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Quotients of the ring and principal ideals. (r/j) (x) M is isomorphic to  *)
(* M/jM, by [a] (x) x |-> [a x], with the inverse [x] |-> [1] (x) x. For a   *)
(* regular element a of r (in an integral domain: every nonzero a),          *)
(* x |-> a (x) x is an isomorphism from M to (a) (x) M, where (a) is the     *)
(* principal ideal as a module.                                              *)
(* ------------------------------------------------------------------------- *)

(* The bilinear map that is lifted sends a coset c of j and an element x to  *)
(* the coset of jM by a x for the elements a of c, written as the sum of the *)
(* sets jM and {a x | a IN c}. It is bilinear as the descent of              *)
(* (a,x) |-> [a x] along r -> r/j (MODULE_BILINEAR_EPIMORPHISM_FACTOR); the  *)
(* inverse of its lift comes from the universal property of M/jM.            *)
let MODULE_ISOMORPHISM_TENSOR_QUOTIENT_RING_MODULE = prove
 (`!r G (e:A->B->B) j.
        module r (G,e) /\ ring_ideal r j
        ==> module_isomorphism r
             (tensor_module r (quotient_module (ring_module r) j,(G,e)),
              quotient_module (G,e)
               (module_ideal_product r (G,e) j (group_carrier G)))
             (tensor_lift r (quotient_module (ring_module r) j,(G,e))
               (quotient_module (G,e)
                 (module_ideal_product r (G,e) j (group_carrier G)))
               (\c x. group_setmul G
                       (module_ideal_product r (G,e) j (group_carrier G))
                       (IMAGE (\a. e a x) c)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`]
    MODULE_IDEAL_PRODUCT_RIGHT_COSET_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                 `group_carrier(G:B group)`] MODULE_IDEAL_PRODUCT_INC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`;
    `group_carrier(G:B group)`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `n = module_ideal_product r (G:B group,e:A->B->B) j (group_carrier G)` THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                 `ring_mul r:A->A->A`; `j:A->bool`]
    QUOTIENT_MODULE_CLAUSES) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                 `ring_mul r:A->A->A`; `j:A->bool`]
    MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    QUOTIENT_MODULE_CLAUSES) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                  SUBMODULE_RING_MODULE; RING_ADDITIVE_GROUP] THEN
  ABBREV_TAC `Q = quotient_module (ring_module r) (j:A->bool)` THEN
  REPLICATE_TAC 2 (DISCH_TAC THEN DISCH_THEN(fun th ->
    MAP_EVERY (ASSUME_TAC o C el (CONJUNCTS th)) [0; 1; 4; 5])) THEN
  SUBGOAL_THEN
   `module r (Q:(A->bool)group#(A->(A->bool)->(A->bool))) /\
    module r (quotient_module (G:B group,e:A->B->B) n)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE; MODULE_RING_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_bilinear r (Q,(G:B group,e:A->B->B),quotient_module (G,e) n)
     (\c x. group_setmul G n (IMAGE (\a. e a x) c))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `ring_module(r:A ring)`;
      `Q:(A->bool)group#(A->(A->bool)->(A->bool))`; `(G:B group,e:A->B->B)`;
      `quotient_module (G:B group,e:A->B->B) n`;
      `right_coset (ring_additive_group r) (j:A->bool)`;
      `\a x. right_coset G n ((e:A->B->B) a x)`]
     MODULE_BILINEAR_EPIMORPHISM_FACTOR) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE; FST; group_kernel;
                    IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_BILINEAR THEN
        EXISTS_TAC `(G:B group,e:A->B->B)` THEN
        ASM_SIMP_TAC[ETA_AX; MODULE_BILINEAR_RING_MODULE] THEN
        ASM_MESON_TAC[module_epimorphism];
        MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(a:A) IN j` ASSUME_TAC THENL
         [ASM_MESON_TAC[]; MODULE_ASM_SIMP_TAC[]]];
      DISCH_THEN(X_CHOOSE_THEN `b:(A->bool)->B->B->bool`
        STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC(MODULE_VAR_RULE MODULE_BILINEAR_EQ) THEN
      EXISTS_TAC `b:(A->bool)->B->B->bool` THEN
      ASM_REWRITE_TAC[FST; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                      FORALL_IN_GSPEC] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset (ring_additive_group r) j (ring_1 r:A) IN
    group_carrier(FST(Q:(A->bool)group#(A->(A->bool)->(A->bool)))) /\
    !a x. a IN ring_carrier r /\ x IN group_carrier G
          ==> pure_tensor r (Q,(G,e))
                (right_coset (ring_additive_group r) j (ring_1 r))
                ((e:A->B->B) a x) =
              pure_tensor r (Q,(G,e))
                (right_coset (ring_additive_group r) j a) x`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN SET_TAC[RING_1]; DISCH_TAC] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `right_coset (ring_additive_group r) j (a:A) =
      SND (Q:(A->bool)group#(A->(A->bool)->(A->bool))) a
          (right_coset (ring_additive_group r) j (ring_1 r))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_1; RING_MUL_RID]; ALL_TAC] THEN
    ASM_SIMP_TAC[REWRITE_RULE[FST; SND] (ISPECL
     [`r:A ring`; `Q:(A->bool)group#(A->(A->bool)->(A->bool))`;
      `(G:B group,e:A->B->B)`] PURE_TENSOR_BILINEAR_GEN)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`;
    `tensor_module r (Q:(A->bool)group#(A->(A->bool)->(A->bool)),
                      (G:B group,e:A->B->B))`;
    `pure_tensor r (Q:(A->bool)group#(A->(A->bool)->(A->bool)),
                    (G:B group,e:A->B->B))
       (right_coset (ring_additive_group r) j (ring_1 r))`]
   (MODULE_VAR_RULE QUOTIENT_MODULE_UNIVERSAL)) THEN
  ASM_REWRITE_TAC[FST] THEN
  MATCH_MP_TAC(TAUT
   `p /\ (p ==> q) /\ (r ==> s) ==> (p /\ q ==> r) ==> s`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PURE_TENSOR];
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP SUBMODULE_GROUP_KERNEL_GEN
     (CONJ (ASSUME `module r (G:B group,e:A->B->B)`) th))) THEN
    REWRITE_TAC[FST] THEN DISCH_TAC THEN SUBST1_TAC(SYM(ASSUME
     `module_ideal_product r (G:B group,e:A->B->B) j (group_carrier G) =
      n`)) THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN MODULE_ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `right_coset (ring_additive_group r) j (a:A) = j`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `Q:(A->bool)group#(A->(A->bool)->(A->bool))`;
      `(G:B group,e:A->B->B)`] PURE_TENSOR_ZERO_GEN) THEN
    ASM_SIMP_TAC[FST];
    DISCH_THEN(X_CHOOSE_THEN `k:(B->bool)->((A->bool)#B->A)->bool`
      STRIP_ASSUME_TAC)] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_IMP_ISOMORPHISM THEN
  EXISTS_TAC `k:(B->bool)->((A->bool)#B->A)->bool` THEN
  MATCH_MP_TAC MODULE_ISOMORPHISMS_TENSOR_LIFT THEN
  ASM_REWRITE_TAC[FST; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  MODULE_ASM_SIMP_TAC[TENSOR_LIFT_GEN; FST; RING_1]);;

let ISOMORPHIC_TENSOR_QUOTIENT_RING_MODULE = prove
 (`!r G (e:A->B->B) j.
        module r (G,e) /\ ring_ideal r j
        ==> isomorphic_module r
             (tensor_module r (quotient_module (ring_module r) j,(G,e)),
              quotient_module (G,e)
               (module_ideal_product r (G,e) j (group_carrier G)))`,
  REWRITE_TAC[isomorphic_module] THEN
  SMT_TAC[MODULE_ISOMORPHISM_TENSOR_QUOTIENT_RING_MODULE]);;

let MODULE_ISOMORPHISM_TENSOR_PRINCIPAL_IDEAL = prove
 (`!r a (M:B group#(A->B->B)).
        ring_regular r a /\ module r M
        ==> module_isomorphism r
             (M,tensor_module r
                 (module_on (ring_module r) (ideal_generated r {a}),M))
             (pure_tensor r
               (module_on (ring_module r) (ideal_generated r {a}),M) a)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `a:A`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_REGULAR_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {a:A}`]
    MODULE_RING_IDEAL) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `J = module_on (ring_module r) (ideal_generated r {a:A})` THEN
  SUBGOAL_THEN `module_isomorphism r (ring_module r,J) (ring_mul r (a:A))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ideal_generated r {a:A} =
      group_image (FST(ring_module r),FST(ring_module r)) (ring_mul r a)`
    (fun th -> EXPAND_TAC "J" THEN REWRITE_TAC[th])
    THENL
     [ASM_SIMP_TAC[IDEAL_GENERATED_SING_ALT; group_image; RING_MODULE;
                   SIMPLE_IMAGE; ETA_AX];
      ALL_TAC] THEN
    SIMP_TAC[MODULE_ISOMORPHISM_ONTO_IMAGE; MODULE_RING_MODULE;
             MODULE_MONOMORPHISM_INJECTIVE] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_module(r:A ring)`; `a:A`]
      MODULE_HOMOMORPHISM_SCALAR_GEN) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `a:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module(r:A ring)`;
                 `(G:B group,e:A->B->B)`; `J:A group#(A->A->A)`;
                 `(G:B group,e:A->B->B)`; `ring_mul r (a:A)`; `\x:B. x`]
    MODULE_ISOMORPHISM_TENSOR_MODULE_MAP) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; MODULE_ISOMORPHISM_ID] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    MODULE_ISOMORPHISM_TENSOR_RING_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(MODULE_VAR_RULE MODULE_ISOMORPHISM_EQ) THEN
  EXISTS_TAC
   `tensor_module_map r (ring_module r,(G:B group,e:A->B->B)) (J,(G,e))
      (ring_mul r (a:A)) (\x:B. x) o
    pure_tensor r (ring_module r,(G,e)) (ring_1 r)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tensor_module r (ring_module r,(G:B group,e:A->B->B))` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_module(r:A ring)`;
                   `(G:B group,e:A->B->B)`; `J:A group#(A->A->A)`;
                   `(G:B group,e:A->B->B)`; `ring_mul r (a:A)`; `\x:B. x`]
      TENSOR_MODULE_MAP_GEN) THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; MODULE_HOMOMORPHISM_ID;
                 MODULE_ISOMORPHISM_IMP_HOMOMORPHISM; RING_MODULE; RING_1;
                 RING_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The tensor-Hom adjunction. Hom(M (x) N,P) is isomorphic to                *)
(* Hom(M,Hom(N,P)), by h |-> (x |-> (y |-> h(x (x) y))); the inverse sends g *)
(* to the lift of (x,y) |-> g x y.                                           *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_TENSOR_HOM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)).
        module r M /\ module r N /\ module r P
        ==> module_isomorphism r
             (hom_module r (tensor_module r (M,N),P),
              hom_module r (M,hom_module r (N,P)))
             (\h. RESTRICTION (group_carrier(FST M))
                    (\x. RESTRICTION (group_carrier(FST N))
                           (\y. h(pure_tensor r (M,N) x y))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `P:D group#(A->D->D)`]
    HOM_MODULE_CLAUSES) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    `P:D group#(A->D->D)`]
      HOM_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`;
    `hom_module r (N:C group#(A->C->C),P:D group#(A->D->D))`]
   HOM_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] MODULE_SMUL_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`] MODULE_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (hom_module r (tensor_module r (M,N),P),
      hom_module r (M,hom_module r (N,P)))
     (\h. RESTRICTION (group_carrier(FST M))
            (\x. RESTRICTION (group_carrier(FST N))
                   (\y. (h:((B#C->A)->bool)->D)
                          (pure_tensor r (M,N) x y))))`
  (LABEL_TAC "phi") THENL
   [ASM_REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                    FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL;
                 MODULE_HOMOMORPHISM_RESTRICTION;
                 RESTRICTION_DEFINED; RESTRICTION_EXTENSION; GROUP_MUL;
                 PURE_TENSOR_BILINEAR_GEN; MODULE_TENSOR_MODULE];
    ALL_TAC] THEN
  USE_THEN "phi" (MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `g:B->C->D` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "g")) THEN
    SUBGOAL_THEN
     `module_bilinear r
       (M:B group#(A->B->B),N:C group#(A->C->C),P:D group#(A->D->D))
       (\x y. (g:B->C->D) x y) /\
      (!x. x IN group_carrier(FST M)
           ==> g x IN EXTENSIONAL (group_carrier(FST N)))`
    STRIP_ASSUME_TAC THENL
     [REMOVE_THEN "g" MP_TAC THEN
      ASM_REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                      FORALL_IN_IMAGE; IN_ELIM_THM; MODULE_BILINEAR_GEN] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION_DEFINED];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC
     `tensor_lift r (M:B group#(A->B->B),N:C group#(A->C->C))
                  (P:D group#(A->D->D)) (\x y. (g:B->C->D) x y)` THEN
    ASM_SIMP_TAC[TENSOR_LIFT_GEN; TENSOR_LIFT_EXTENSIONAL] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(M:B group#(A->B->B)))` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(N:C group#(A->C->C)))` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION_DEFINED;
                 TENSOR_LIFT_GEN];
    MAP_EVERY X_GEN_TAC
     [`h:((B#C->A)->bool)->D`; `h':((B#C->A)->bool)->D`] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC
     `group_carrier(FST(tensor_module r (M:B group#(A->B->B),
                                         N:C group#(A->C->C))))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
    EXISTS_TAC `P:D group#(A->D->D)` THEN ASM_SIMP_TAC[]]);;

let ISOMORPHIC_TENSOR_HOM_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)).
        module r M /\ module r N /\ module r P
        ==> isomorphic_module r
             (hom_module r (tensor_module r (M,N),P),
              hom_module r (M,hom_module r (N,P)))`,
  REWRITE_TAC[isomorphic_module] THEN
  SMT_TAC[MODULE_ISOMORPHISM_TENSOR_HOM]);;

(* ------------------------------------------------------------------------- *)
(* Right exactness. If M1 -u-> M2 -v-> M3 -> 0 is exact then so is           *)
(* M1 (x) N -> M2 (x) N -> M3 (x) N -> 0. The kernel of v (x) 1 lies in the  *)
(* image I of u (x) 1 because y (x) z |-> [x (x) z], for any x with v x = y, *)
(* is a well-defined bilinear map into (M2 (x) N)/I                          *)
(* (MODULE_BILINEAR_EPIMORPHISM_FACTOR). Hence (M/n) (x) N is isomorphic to  *)
(* (M (x) N)/image(n (x) N) for a submodule n of M. The same holds in the    *)
(* second factor: the swap x (x) y <-> y (x) x carries the image of u (x) 1  *)
(* and the kernel of v (x) 1 onto those of 1 (x) u and 1 (x) v               *)
(* (TENSOR_MODULE_MAP_SWAP_IMAGE_KERNEL).                                    *)
(* ------------------------------------------------------------------------- *)

let TENSOR_MODULE_MAP_KERNEL_SUBSET_GEN = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     (N:E group#(A->E->E)) u v.
        module r M1 /\ module r M2 /\ module r N /\
        module_homomorphism r (M1,M2) u /\
        module_epimorphism r (M2,M3) v /\
        group_kernel (FST M2,FST M3) v SUBSET group_image (FST M1,FST M2) u
        ==> group_kernel (FST(tensor_module r (M2,N)),
                          FST(tensor_module r (M3,N)))
              (tensor_module_map r (M2,N) (M3,N) v (\z. z))
            SUBSET
            group_image (FST(tensor_module r (M1,N)),
                         FST(tensor_module r (M2,N)))
              (tensor_module_map r (M1,N) (M2,N) u (\z. z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [module_epimorphism]) THEN
  EVERY_ASSUM(fun th -> try ASSUME_TAC(MATCH_MP
    MODULE_HOMOMORPHISM_IN_CARRIER th) with Failure _ -> ALL_TAC) THEN
  SUBGOAL_THEN `module r (M3:D group#(A->D->D))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE]; ALL_TAC] THEN
  ABBREV_TAC
   `j = group_image (FST(tensor_module r (M1,N)),FST(tensor_module r (M2,N)))
         (tensor_module_map r (M1:B group#(A->B->B),N:E group#(A->E->E))
                              (M2:C group#(A->C->C),N) u (\z. z))` THEN
  SUBGOAL_THEN
   `submodule r
     (tensor_module r (M2:C group#(A->C->C),N:E group#(A->E->E))) j /\
    !x z. x IN group_carrier(FST(M1:B group#(A->B->B))) /\
          z IN group_carrier(FST N)
          ==> pure_tensor r (M2,N) ((u:B->C) x) z IN j`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_GROUP_IMAGE_GEN;
      REPEAT STRIP_TAC THEN REWRITE_TAC[group_image; IN_IMAGE] THEN
      EXISTS_TAC
       `pure_tensor r (M1:B group#(A->B->B),N:E group#(A->E->E)) x z`] THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_MODULE_MAP_GEN;
                 MODULE_HOMOMORPHISM_ID; PURE_TENSOR_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_module r (M2:C group#(A->C->C),N:E group#(A->E->E))`;
    `j:((C#E->A)->bool)->bool`]
   (MODULE_VAR_RULE MODULE_EPIMORPHISM_RIGHT_COSET)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_module r (M2:C group#(A->C->C),N:E group#(A->E->E))`;
    `j:((C#E->A)->bool)->bool`]
   (MODULE_VAR_RULE QUOTIENT_MODULE_CLAUSES)) THEN
  ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    ASSUME_TAC(CONJUNCT1(funpow 5 CONJUNCT2 th))) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [module_epimorphism]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`;
    `N:E group#(A->E->E)`;
    `quotient_module
      (tensor_module r (M2:C group#(A->C->C),N:E group#(A->E->E))) j`;
    `v:C->D`;
    `\x z. right_coset (FST(tensor_module r (M2,N))) j
            (pure_tensor r (M2:C group#(A->C->C),N:E group#(A->E->E)) x z)`]
   MODULE_BILINEAR_EPIMORPHISM_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_BILINEAR THEN
      EXISTS_TAC
       `tensor_module r (M2:C group#(A->C->C),N:E group#(A->E->E))` THEN
      ASM_SIMP_TAC[ETA_AX; MODULE_BILINEAR_PURE_TENSOR];
      MAP_EVERY X_GEN_TAC [`x:C`; `z:E`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(x:C) IN group_image (FST(M1:B group#(A->B->B)),
                             FST(M2:C group#(A->C->C))) u`
      MP_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[group_image; IN_IMAGE]] THEN
      DISCH_THEN(X_CHOOSE_THEN `x1:B`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      ASM_SIMP_TAC[PURE_TENSOR_IN_CARRIER]];
    DISCH_THEN(X_CHOOSE_THEN `b:D->E->((C#E->A)->bool)->bool`
      STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M3:D group#(A->D->D)`; `N:E group#(A->E->E)`;
    `quotient_module
      (tensor_module r (M2:C group#(A->C->C),N:E group#(A->E->E))) j`;
    `b:D->E->((C#E->A)->bool)->bool`] TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_TENSOR_MODULE] THEN
  ABBREV_TAC
   `g = tensor_lift r (M3:D group#(A->D->D),N:E group#(A->E->E))
         (quotient_module (tensor_module r (M2:C group#(A->C->C),N)) j) b` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g") ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(tensor_module r (M2,N)))
        ==> right_coset (FST(tensor_module r (M2,N))) j w =
            g (tensor_module_map r
                (M2:C group#(A->C->C),N:E group#(A->E->E))
                (M3:D group#(A->D->D),N) v (\z. z) w)`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
    EXISTS_TAC
     `quotient_module
       (tensor_module r (M2:C group#(A->C->C),N:E group#(A->E->E))) j` THEN
    ASM_SIMP_TAC[ETA_AX; TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC
     `tensor_module r (M3:D group#(A->D->D),N:E group#(A->E->E))` THEN
    ASM_SIMP_TAC[ETA_AX; TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID];
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `w:(C#E->A)->bool` THEN
    DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "g" (SUBST1_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    ASM_SIMP_TAC[]]);;

let TENSOR_MODULE_MAP_KERNEL_SUBSET = prove
 (`!r G1 (e1:A->B->B) G2 (e2:A->C->C) G3 (e3:A->D->D) H (f:A->E->E) u v.
        module r (G1,e1) /\ module r (G2,e2) /\ module r (H,f) /\
        module_homomorphism r ((G1,e1),(G2,e2)) u /\
        module_epimorphism r ((G2,e2),(G3,e3)) v /\
        group_kernel (G2,G3) v SUBSET group_image (G1,G2) u
        ==> group_kernel (FST(tensor_module r ((G2,e2),(H,f))),
                          FST(tensor_module r ((G3,e3),(H,f))))
              (tensor_module_map r ((G2,e2),(H,f)) ((G3,e3),(H,f)) v (\z. z))
            SUBSET
            group_image (FST(tensor_module r ((G1,e1),(H,f))),
                         FST(tensor_module r ((G2,e2),(H,f))))
              (tensor_module_map r ((G1,e1),(H,f)) ((G2,e2),(H,f))
                                 u (\z. z))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G1:B group,e1:A->B->B)`; `(G2:C group,e2:A->C->C)`;
    `(G3:D group,e3:A->D->D)`; `(H:E group,f:A->E->E)`; `u:B->C`; `v:C->D`]
   TENSOR_MODULE_MAP_KERNEL_SUBSET_GEN) THEN
  REWRITE_TAC[FST]);;

let TENSOR_MODULE_RIGHT_EXACT = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     (N:E group#(A->E->E)) u v.
        module r M1 /\ module r M2 /\ module r N /\
        module_exactness r (M1,M2,M3) (u,v) /\ module_epimorphism r (M2,M3) v
        ==> module_exactness r
              (tensor_module r (M1,N),tensor_module r (M2,N),
               tensor_module r (M3,N))
              (tensor_module_map r (M1,N) (M2,N) u (\z. z),
               tensor_module_map r (M2,N) (M3,N) v (\z. z)) /\
            module_epimorphism r
              (tensor_module r (M2,N),tensor_module r (M3,N))
              (tensor_module_map r (M2,N) (M3,N) v (\z. z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_exactness] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID;
               MODULE_EPIMORPHISM_TENSOR_MODULE_MAP;
               MODULE_EPIMORPHISM_ID] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `M1:B group#(A->B->B)`; `N:E group#(A->E->E)`;
      `M2:C group#(A->C->C)`; `N:E group#(A->E->E)`; `u:B->C`; `\z:E. z`]
     TENSOR_MODULE_MAP_GEN) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      CONJUNCT1) THEN
    ASM_SIMP_TAC[SUBSET; group_image; group_kernel; FORALL_IN_IMAGE;
                 IN_ELIM_THM] THEN
    MATCH_MP_TAC(MODULE_VAR_RULE TENSOR_MODULE_MAP_COMPOSE_ZERO) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_image; group_kernel]) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    MATCH_MP_TAC TENSOR_MODULE_MAP_KERNEL_SUBSET_GEN THEN
    ASM_REWRITE_TAC[SUBSET_REFL]]);;

let ISOMORPHIC_TENSOR_QUOTIENT_MODULE = prove
 (`!r G (e:A->B->B) n H (f:A->C->C).
        module r (G,e) /\ submodule r (G,e) n /\ module r (H,f)
        ==> isomorphic_module r
             (tensor_module r (quotient_module (G,e) n,(H,f)),
              quotient_module (tensor_module r ((G,e),(H,f)))
               (group_image
                 (FST(tensor_module r ((subgroup_generated G n,e),(H,f))),
                  FST(tensor_module r ((G,e),(H,f))))
                 (tensor_module_map r ((subgroup_generated G n,e),(H,f))
                                      ((G,e),(H,f)) (\x. x) (\z. z))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    SHORT_EXACT_MODULE_SEQUENCE_SUBMODULE) THEN
  ASM_REWRITE_TAC[short_exact_module_sequence] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(subgroup_generated G (n:B->bool),e:A->B->B)`;
    `(G:B group,e:A->B->B)`; `quotient_module (G:B group,e:A->B->B) n`;
    `(H:C group,f:A->C->C)`; `\x:B. x`; `right_coset G (n:B->bool)`]
   TENSOR_MODULE_RIGHT_EXACT) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; module_exactness] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o CONJUNCT2 o CONJUNCT2)
    ASSUME_TAC) THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_EPIMORPHISM_QUOTIENT THEN
  ASM_REWRITE_TAC[MODULE_TENSOR_MODULE]);;

let TENSOR_MODULE_MAP_SWAP_IMAGE_KERNEL = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     (N:E group#(A->E->E)) u v.
        module r M1 /\ module r M2 /\ module r M3 /\ module r N /\
        module_homomorphism r (M1,M2) u /\ module_homomorphism r (M2,M3) v
        ==> group_image (FST(tensor_module r (N,M1)),
                         FST(tensor_module r (N,M2)))
              (tensor_module_map r (N,M1) (N,M2) (\z. z) u) =
            IMAGE (tensor_lift r (M2,N) (tensor_module r (N,M2))
                               (\x y. pure_tensor r (N,M2) y x))
              (group_image (FST(tensor_module r (M1,N)),
                            FST(tensor_module r (M2,N)))
                (tensor_module_map r (M1,N) (M2,N) u (\z. z))) /\
            group_kernel (FST(tensor_module r (N,M2)),
                          FST(tensor_module r (N,M3)))
              (tensor_module_map r (N,M2) (N,M3) (\z. z) v) =
            IMAGE (tensor_lift r (M2,N) (tensor_module r (N,M2))
                               (\x y. pure_tensor r (N,M2) y x))
              (group_kernel (FST(tensor_module r (M2,N)),
                             FST(tensor_module r (M3,N)))
                (tensor_module_map r (M2,N) (M3,N) v (\z. z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_IMAGE_KERNEL_LADDER THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `tensor_lift r (M1,N) (tensor_module r (N,M1))
      (\x y. pure_tensor r (N:E group#(A->E->E),M1:B group#(A->B->B)) y x)`;
    `tensor_lift r (M3,N) (tensor_module r (N,M3))
      (\x y. pure_tensor r (N:E group#(A->E->E),M3:D group#(A->D->D)) y x)`]
  THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_TENSOR_SWAP; TENSOR_MODULE_MAP_GEN;
               MODULE_HOMOMORPHISM_ID; TENSOR_MODULE_MAP_SWAP;
               MODULE_ISOMORPHISM_IMP_EPIMORPHISM;
               MODULE_ISOMORPHISM_IMP_MONOMORPHISM]);;

let TENSOR_MODULE_MAP_KERNEL_SUBSET_RIGHT = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     (N:E group#(A->E->E)) u v.
        module r M1 /\ module r M2 /\ module r N /\
        module_homomorphism r (M1,M2) u /\
        module_epimorphism r (M2,M3) v /\
        group_kernel (FST M2,FST M3) v SUBSET group_image (FST M1,FST M2) u
        ==> group_kernel (FST(tensor_module r (N,M2)),
                          FST(tensor_module r (N,M3)))
              (tensor_module_map r (N,M2) (N,M3) (\z. z) v)
            SUBSET
            group_image (FST(tensor_module r (N,M1)),
                         FST(tensor_module r (N,M2)))
              (tensor_module_map r (N,M1) (N,M2) (\z. z) u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module r (M3:D group#(A->D->D))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [module_epimorphism]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`;
    `M3:D group#(A->D->D)`; `N:E group#(A->E->E)`; `u:B->C`; `v:C->D`]
   TENSOR_MODULE_MAP_SWAP_IMAGE_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC IMAGE_SUBSET THEN
  MATCH_MP_TAC TENSOR_MODULE_MAP_KERNEL_SUBSET_GEN THEN ASM_REWRITE_TAC[]);;

let TENSOR_MODULE_RIGHT_EXACT_RIGHT = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     (N:E group#(A->E->E)) u v.
        module r M1 /\ module r M2 /\ module r N /\
        module_exactness r (M1,M2,M3) (u,v) /\
        module_epimorphism r (M2,M3) v
        ==> module_exactness r
              (tensor_module r (N,M1),tensor_module r (N,M2),
               tensor_module r (N,M3))
              (tensor_module_map r (N,M1) (N,M2) (\z. z) u,
               tensor_module_map r (N,M2) (N,M3) (\z. z) v) /\
            module_epimorphism r
              (tensor_module r (N,M2),tensor_module r (N,M3))
              (tensor_module_map r (N,M2) (N,M3) (\z. z) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module r (M3:D group#(A->D->D))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`;
    `M3:D group#(A->D->D)`; `N:E group#(A->E->E)`; `u:B->C`; `v:C->D`]
   TENSOR_MODULE_RIGHT_EXACT) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_exactness]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`;
    `M3:D group#(A->D->D)`; `N:E group#(A->E->E)`; `u:B->C`; `v:C->D`]
   TENSOR_MODULE_MAP_SWAP_IMAGE_KERNEL) THEN
  ASM_REWRITE_TAC[module_exactness] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_EPIMORPHISM_TENSOR_MODULE_MAP THEN
  ASM_REWRITE_TAC[MODULE_EPIMORPHISM_ID]);;

(* ------------------------------------------------------------------------- *)
(* Triviality and finite generation. The tensor product with a trivial       *)
(* module is trivial; tensor products of finitely generated modules are      *)
(* finitely generated; every element of M (x) N is the image of an element   *)
(* of M0 (x) N for the span M0 of a finite subset of M                       *)
(* (TENSOR_MODULE_FINITARY); over a local ring, M (x) N is nontrivial when M *)
(* and N are finitely generated and nontrivial.                              *)
(* ------------------------------------------------------------------------- *)

let TENSOR_MODULE_TRIVIAL_LEFT,TENSOR_MODULE_TRIVIAL_RIGHT =
 (CONJ_PAIR o prove)
 (`(!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        trivial_group(FST M)
        ==> trivial_group(FST(tensor_module r (M,N)))) /\
   (!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        trivial_group(FST N)
        ==> trivial_group(FST(tensor_module r (M,N))))`,
  REWRITE_TAC[TRIVIAL_GROUP_SUBSET] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TENSOR_MODULE_INDUCT THEN
  SIMP_TAC[MODULE_VAR_RULE SUBMODULE_TRIVIAL; MODULE_TENSOR_MODULE;
           IN_SING] THEN
  ASM_MESON_TAC[SUBSET; IN_SING; PURE_TENSOR_ZERO_GEN]);;

let FINITELY_GENERATED_TENSOR_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\
        finitely_generated_module r M /\ finitely_generated_module r N
        ==> finitely_generated_module r (tensor_module r (M,N))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC)
                    (X_CHOOSE_THEN `t:C->bool` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC
   `{pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) x y |
     x IN s /\ y IN t}` THEN
  ASM_SIMP_TAC[MODULE_SPAN_PURE_TENSOR_SPANNING; FINITE_PRODUCT_DEPENDENT] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; PURE_TENSOR_IN_CARRIER]);;

let TENSOR_MODULE_FINITARY = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) z.
        module r M /\ module r N /\
        z IN group_carrier(FST(tensor_module r (M,N)))
        ==> ?g w. FINITE g /\ g SUBSET group_carrier(FST M) /\
                  w IN group_carrier
                        (FST(tensor_module r
                              (module_on M (module_span r M g),N))) /\
                  tensor_module_map r (module_on M (module_span r M g),N)
                                      (M,N) (\x. x) (\y. y) w = z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    `IMAGE (\p. pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C))
                             (FST p) (SND p))
           (group_carrier(FST M) CROSS group_carrier(FST N))`;
    `z:(B#C->A)->bool`] MODULE_SPAN_FINITARY) THEN
  ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN ANTS_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (\p. pure_tensor r (M:B group#(A->B->B),N:C group#(A->C->C))
                              (FST p) (SND p))
            (group_carrier(FST M) CROSS group_carrier(FST N)) =
      {pure_tensor r (M,N) x y | x,y |
       x IN group_carrier(FST M) /\ y IN group_carrier(FST N)}`
     (fun th ->
        ASM_REWRITE_TAC[th; MODULE_VAR_RULE MODULE_SPAN_PURE_TENSOR]) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM;
                IN_CROSS] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[TAUT `p /\ q /\ r <=> (p /\ q) /\ r`; FINITE_SUBSET_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:((B#C->A)->bool)->bool` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `q:B#C->bool` STRIP_ASSUME_TAC) MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "z") THEN
  SUBGOAL_THEN
   `!x y. (x:B,y:C) IN q
          ==> x IN group_carrier(FST(M:B group#(A->B->B))) /\
              y IN group_carrier(FST(N:C group#(A->C->C)))`
  ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET; IN_CROSS]; ALL_TAC] THEN
  EXISTS_TAC `IMAGE FST (q:B#C->bool)` THEN
  ABBREV_TAC
   `n = module_span r (M:B group#(A->B->B)) (IMAGE FST (q:B#C->bool))` THEN
  SUBGOAL_THEN
   `submodule r (M:B group#(A->B->B)) n /\
    (!x y. (x:B,y:C) IN q ==> x IN n)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SPAN_INC_GEN THEN
      REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `z IN group_image
          (FST(tensor_module r
                (module_on (M:B group#(A->B->B)) n,N:C group#(A->C->C))),
           FST(tensor_module r (M,N)))
          (tensor_module_map r (module_on M n,N) (M,N) (\x. x) (\y. y))`
  MP_TAC THENL
   [REMOVE_THEN "z" (MATCH_MP_TAC o MATCH_MP (SET_RULE
     `(z:Z) IN s ==> s SUBSET t ==> z IN t`)) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_GROUP_IMAGE_GEN THEN
      ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_MODULE_MAP_GEN;
                   MODULE_MODULE_ON; MODULE_HOMOMORPHISM_ID;
                   MODULE_HOMOMORPHISM_FROM_SUBMODULE];
      ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE `(t:Z->bool) SUBSET u ==> s INTER t SUBSET u`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:C`] THEN DISCH_TAC THEN
    REWRITE_TAC[group_image; IN_IMAGE] THEN
    EXISTS_TAC
     `pure_tensor r (module_on (M:B group#(A->B->B)) n,N:C group#(A->C->C))
                    x y` THEN
    SUBGOAL_THEN
     `(x:B) IN n /\ (y:C) IN group_carrier(FST(N:C group#(A->C->C)))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[PURE_TENSOR_IN_CARRIER; TENSOR_MODULE_MAP_GEN;
                 MODULE_MODULE_ON; MODULE_HOMOMORPHISM_ID;
                 MODULE_HOMOMORPHISM_FROM_SUBMODULE;
                 ISPEC `r:A ring` CARRIER_MODULE_ON_SUBMODULE];
    REWRITE_TAC[group_image; IN_IMAGE] THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM] THEN
    ASM_MESON_TAC[]]);;

let TENSOR_MODULE_NONTRIVIAL_LOCAL_RING = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        local_ring r /\ module r M /\ module r N /\
        finitely_generated_module r M /\ finitely_generated_module r N /\
        ~trivial_group(FST M) /\ ~trivial_group(FST N)
        ==> ~trivial_group(FST(tensor_module r (M,N)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
    FINITELY_GENERATED_MODULE_CYCLIC_QUOTIENT) THEN
  ASM_REWRITE_TAC[FST; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:B->bool`; `j:A->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal r (j:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[proper_ideal]; ALL_TAC] THEN
  ABBREV_TAC
   `k = module_ideal_product r (H:C group,f:A->C->C) j (group_carrier H)` THEN
  SUBGOAL_THEN `submodule r (H:C group,f:A->C->C) k` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(k = group_carrier(H:C group))` MP_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~trivial_group(H:C group)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_NAKAYAMA_TRIVIAL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `f:A->C->C`; `j:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PROPER_IDEAL_SUBSET_NONUNITS) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(p ==> q) ==> ~q ==> ~p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`H:C group`; `k:C->bool`] TRIVIAL_QUOTIENT_GROUP_EQ) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `quotient_group H k = FST(quotient_module (H:C group,f:A->C->C) k)`
  SUBST1_TAC THENL [REWRITE_TAC[quotient_module; FST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`; `j:A->bool`]
    ISOMORPHIC_TENSOR_QUOTIENT_RING_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_module (G:B group,e:A->B->B) n`;
    `(H:C group,f:A->C->C)`; `quotient_module (ring_module r) (j:A->bool)`;
    `(H:C group,f:A->C->C)`] ISOMORPHIC_TENSOR_MODULES) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_QUOTIENT_RING_MODULE;
               ISOMORPHIC_MODULE_REFL] THEN
  ANTS_TAC THENL
   [ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE];
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY)] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))`;
    `tensor_module r (quotient_module (G:B group,e:A->B->B) n,
                      (H:C group,f:A->C->C))`;
    `tensor_module_map r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))
       (quotient_module (G,e) n,(H,f)) (right_coset G n) (\z:C. z)`]
   TRIVIAL_MODULE_EPIMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC MODULE_EPIMORPHISM_TENSOR_MODULE_MAP THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_EPIMORPHISM_RIGHT_COSET] THEN
  REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE; MODULE_HOMOMORPHISM_ID;
              IMAGE_ID]);;

(* ------------------------------------------------------------------------- *)
(* The tensor product with a dual. For a finite free module M, the tensor    *)
(* product of its dual with any module N is isomorphic to Hom(M,N): both are *)
(* a product of copies of N indexed by a basis of M.                         *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHIC_TENSOR_DUAL_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\ finite_free_module r M
        ==> isomorphic_module r
             (tensor_module r (dual_module r M,N),hom_module r (M,N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `finite_free_module r (M:B group#(A->B->B))` THEN
  GEN_REWRITE_TAC LAND_CONV [finite_free_module] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `isomorphic_module r
     (dual_module r (M:B group#(A->B->B)),free_module r (b:B->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `ring_module (r:A ring)`;
                   `b:B->bool`] ISOMORPHIC_HOM_MODULE_BASIS) THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; GSYM dual_module; free_module;
                 SUM_MODULE_EQ_PRODUCT_MODULE];
    ALL_TAC] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `tensor_module r (free_module r (b:B->bool),N:C group#(A->C->C))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_TENSOR_MODULES THEN
    ASM_SIMP_TAC[MODULE_DUAL_MODULE; ISOMORPHIC_MODULE_REFL];
    ALL_TAC] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `tensor_module r (N:C group#(A->C->C),free_module r (b:B->bool))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_TENSOR_MODULE_SYM THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE];
    ALL_TAC] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `product_module (b:B->bool) (\i. N:C group#(A->C->C))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_MODULE_EQ_PRODUCT_MODULE] THEN
    ASM_MESON_TAC[MODULE_ISOMORPHISM_TENSOR_FREE_MODULE_SUM_MODULE;
                  MODULE_ISOMORPHISM_IMP_ISOMORPHIC];
    ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
    MATCH_MP_TAC ISOMORPHIC_HOM_MODULE_BASIS THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The dual of a tensor product. With M* for dual_module r M of              *)
(* Algebra/modules.ml, dual_tensor_map r (M,N) is the homomorphism from      *)
(* M* (x) N* to (M (x) N)* that sends f (x) g to the functional              *)
(* x (x) y |-> f(x) g(y) (DUAL_TENSOR_LIFT, DUAL_TENSOR_MAP). It is natural  *)
(* in M and N (NATURALITY_DUAL_TENSOR_MAP). For the free modules on finite   *)
(* sets k and l it is an isomorphism: through the dual bases and             *)
(* free k (x) free l = free (k CROSS l), both sides are free on k CROSS l,   *)
(* and the two maps agree on the basis                                       *)
(* (MODULE_ISOMORPHISM_DUAL_TENSOR_MAP_FREE). For finite free modules M and  *)
(* N it is an isomorphism by naturality                                      *)
(* (MODULE_ISOMORPHISM_DUAL_TENSOR_MAP).                                     *)
(* ------------------------------------------------------------------------- *)

let dual_tensor_map = new_definition
 `dual_tensor_map r (M:B group#(A->B->B),N:C group#(A->C->C)) =
        tensor_lift r (dual_module r M,dual_module r N)
         (dual_module r (tensor_module r (M,N)))
         (\f g. tensor_lift r (M,N) (ring_module r)
                  (\x y. ring_mul r (f x) (g y)))`;;

let DUAL_TENSOR_MODULE_EQ = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) u v.
        u IN group_carrier(FST(dual_module r (tensor_module r (M,N)))) /\
        v IN group_carrier(FST(dual_module r (tensor_module r (M,N)))) /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> u(pure_tensor r (M,N) x y) =
                   v(pure_tensor r (M,N) x y))
        ==> u = v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
    `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`]
    DUAL_MODULE_CLAUSES) THEN
  REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
  DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1(CONJUNCT2 th); IN_ELIM_THM])) THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `group_carrier(FST(tensor_module r
    (M:B group#(A->B->B),N:C group#(A->C->C))))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `ring_module(r:A ring)`; `u:((B#C->A)->bool)->A`;
    `v:((B#C->A)->bool)->A`]
   MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE]);;

let DUAL_TENSOR_LIFT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g.
        module r M /\ module r N /\
        f IN group_carrier(FST(dual_module r M)) /\
        g IN group_carrier(FST(dual_module r N))
        ==> tensor_lift r (M,N) (ring_module r) (\x y. ring_mul r (f x) (g y))
            IN group_carrier(FST(dual_module r (tensor_module r (M,N)))) /\
            !x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                  ==> tensor_lift r (M,N) (ring_module r)
                        (\x y. ring_mul r (f x) (g y))
                        (pure_tensor r (M,N) x y) =
                      ring_mul r (f x) (g y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_bilinear r (M,N,ring_module r)
      (\x y. ring_mul r ((f:B->A) x) ((g:C->A) y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `f:B->A`]
      IN_DUAL_MODULE) THEN
    MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `g:C->A`]
      IN_DUAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[MODULE_BILINEAR_GEN; ring_module; RING_ADDITIVE_GROUP;
                FST; SND] THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD_RDISTRIB; RING_ADD_LDISTRIB;
     RING_RULE
     `ring_mul r (ring_mul r a x) y = ring_mul r a (ring_mul r x y) /\
      ring_mul r x (ring_mul r a y) = ring_mul r a (ring_mul r x y):A`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `ring_module(r:A ring)`;
                 `\x y. ring_mul r ((f:B->A) x) ((g:C->A) y)`]
    TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DUAL_MODULE; MODULE_TENSOR_MODULE; IN_ELIM_THM;
               TENSOR_LIFT_EXTENSIONAL]);;

let DUAL_TENSOR_MAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> module_homomorphism r
             (tensor_module r (dual_module r M,dual_module r N),
              dual_module r (tensor_module r (M,N)))
             (dual_tensor_map r (M,N)) /\
            (!f g x y.
                f IN group_carrier(FST(dual_module r M)) /\
                g IN group_carrier(FST(dual_module r N)) /\
                x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                ==> dual_tensor_map r (M,N)
                     (pure_tensor r (dual_module r M,dual_module r N) f g)
                     (pure_tensor r (M,N) x y) =
                    ring_mul r (f x) (g y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!f x. f IN group_carrier(FST(dual_module r (M:B group#(A->B->B)))) /\
           x IN group_carrier(FST M) ==> (f:B->A) x IN ring_carrier r) /\
    (!g y. g IN group_carrier(FST(dual_module r (N:C group#(A->C->C)))) /\
           y IN group_carrier(FST N) ==> (g:C->A) y IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_DUAL_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `dual_module r (M:B group#(A->B->B))`]
    MODULE_SMUL_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `dual_module r (N:C group#(A->C->C))`]
    MODULE_SMUL_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `dual_module r (tensor_module r
                   (M:B group#(A->B->B),N:C group#(A->C->C)))`]
    MODULE_SMUL_GEN) THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_TENSOR_MODULE] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `dual_module r (M:B group#(A->B->B))`;
    `dual_module r (N:C group#(A->C->C))`;
    `dual_module r (tensor_module r
       (M:B group#(A->B->B),N:C group#(A->C->C)))`;
    `\f g. tensor_lift r (M:B group#(A->B->B),N:C group#(A->C->C))
             (ring_module r) (\x y. ring_mul r ((f:B->A) x) ((g:C->A) y))`]
    TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_TENSOR_MODULE;
               GSYM dual_tensor_map] THEN
  ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[DUAL_TENSOR_LIFT]] THEN
  REWRITE_TAC[MODULE_BILINEAR_GEN] THEN ASM_SIMP_TAC[DUAL_TENSOR_LIFT] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                       `N:C group#(A->C->C)`] DUAL_TENSOR_MODULE_EQ) THEN
  ASM_SIMP_TAC[DUAL_TENSOR_LIFT; GROUP_MUL; DUAL_MODULE_APPLY; ETA_AX;
               PURE_TENSOR_BILINEAR_GEN; MODULE_TENSOR_MODULE;
               RING_ADD_RDISTRIB; RING_ADD_LDISTRIB; RING_MUL;
     RING_RULE
     `ring_mul r (ring_mul r a x) y = ring_mul r a (ring_mul r x y) /\
      ring_mul r x (ring_mul r a y) = ring_mul r a (ring_mul r x y):A`]);;

let NATURALITY_DUAL_TENSOR_MAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) u v w.
        module r M /\ module r N /\ module r M' /\ module r N' /\
        module_homomorphism r (M',M) u /\ module_homomorphism r (N',N) v /\
        w IN group_carrier
              (FST(tensor_module r (dual_module r M,dual_module r N)))
        ==> dual_module_map (tensor_module r (M',N'))
              (tensor_module_map r (M',N') (M,N) u v)
              (dual_tensor_map r (M,N) w) =
            dual_tensor_map r (M',N')
             (tensor_module_map r (dual_module r M,dual_module r N)
                (dual_module r M',dual_module r N')
                (dual_module_map M' u) (dual_module_map N' v) w)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SPEC_TAC(`w:(((B->A)#(C->A))->A)->bool`,`w:(((B->A)#(C->A))->A)->bool`) THEN
  SUBGOAL_THEN
   `module_homomorphism r (dual_module r M,dual_module r M')
     (dual_module_map M' (u:D->B)) /\
    module_homomorphism r (dual_module r N,dual_module r N')
     (dual_module_map N' (v:E->C)) /\
    module_homomorphism r
     (tensor_module r (dual_module r M,dual_module r N),
      dual_module r (tensor_module r (M,N)))
     (dual_tensor_map r (M:B group#(A->B->B),N:C group#(A->C->C))) /\
    module_homomorphism r
     (tensor_module r (dual_module r M',dual_module r N'),
      dual_module r (tensor_module r (M',N')))
     (dual_tensor_map r (M':D group#(A->D->D),N':E group#(A->E->E))) /\
    module_homomorphism r
     (dual_module r (tensor_module r (M,N)),
      dual_module r (tensor_module r (M',N')))
     (dual_module_map (tensor_module r (M',N'))
       (tensor_module_map r (M',N') (M,N) u v))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DUAL_MODULE_MAP; DUAL_TENSOR_MAP; MODULE_TENSOR_MODULE;
                 TENSOR_MODULE_MAP_GEN];
    ALL_TAC] THEN
  EVERY_ASSUM(fun th -> try ASSUME_TAC(MATCH_MP
    MODULE_HOMOMORPHISM_IN_CARRIER th) with Failure _ -> ALL_TAC) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC
   `dual_module r (tensor_module r (M':D group#(A->D->D),
                                    N':E group#(A->E->E)))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC
     `dual_module r (tensor_module r (M:B group#(A->B->B),
                                      N:C group#(A->C->C)))` THEN
    ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC
     `tensor_module r (dual_module r (M':D group#(A->D->D)),
                       dual_module r (N':E group#(A->E->E)))` THEN
    ASM_SIMP_TAC[ETA_AX; TENSOR_MODULE_MAP_GEN; MODULE_DUAL_MODULE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:B->A`; `g:C->A`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_DUAL_MODULE] THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `M':D group#(A->D->D)`;
                       `N':E group#(A->E->E)`] DUAL_TENSOR_MODULE_EQ) THEN
  ASM_SIMP_TAC[PURE_TENSOR_IN_CARRIER; DUAL_TENSOR_MAP] THEN
  REWRITE_TAC[dual_module_map] THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED; PURE_TENSOR_IN_CARRIER;
               TENSOR_MODULE_MAP_GEN; DUAL_TENSOR_MAP]);;

let MODULE_ISOMORPHISM_DUAL_TENSOR_MAP_FREE = prove
 (`!(r:A ring) (k:K->bool) (l:L->bool).
        FINITE k /\ FINITE l
        ==> module_isomorphism r
             (tensor_module r (dual_module r (free_module r k),
                               dual_module r (free_module r l)),
              dual_module r
               (tensor_module r (free_module r k,free_module r l)))
             (dual_tensor_map r (free_module r k,free_module r l))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `l:L->bool`]
    MODULE_ISOMORPHISM_TENSOR_FREE_MODULE) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
    `free_module (r:A ring) (l:L->bool)`;
    `free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool))`;
    `\x y. RESTRICTION ((k:K->bool) CROSS (l:L->bool))
            (\p. ring_mul (r:A ring) ((x:K->A)(FST p)) ((y:L->A)(SND p)))`]
   TENSOR_LIFT_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE; MODULE_BILINEAR_FREE_MODULE_CROSS] THEN
  ABBREV_TAC
   `tc = tensor_lift r (free_module r (k:K->bool),free_module r (l:L->bool))
          (free_module r (k CROSS l))
          (\x y. RESTRICTION (k CROSS l)
                  (\p. ring_mul (r:A ring) (x(FST p)) (y(SND p))))` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    X_CHOOSE_THEN `s:(K#L->A)->(((K->A)#(L->A)->A)->bool)` STRIP_ASSUME_TAC
     (MATCH_MP MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN th)) THEN
  MAP_EVERY (fun t -> ASSUME_TAC(CONJUNCT1(MATCH_MP
    (ISPEC `r:A ring` MODULE_ISOMORPHISM_DUAL_FREE_MODULE) (ASSUME t))))
   [`FINITE(k:K->bool)`; `FINITE(l:L->bool)`] THEN
  EVERY_ASSUM(fun th -> try ASSUME_TAC(BETA_RULE(MATCH_MP
    MODULE_HOMOMORPHISM_IN_CARRIER
    (MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM th)))
   with Failure _ -> ALL_TAC) THEN
  SUBGOAL_THEN
   `module_isomorphism r
     (dual_module r (tensor_module r (free_module r k,free_module r l)),
      free_module r (k CROSS l))
     ((\f. RESTRICTION (k CROSS l)
            (\i. f(free_module_basis (r:A ring) (k CROSS l) i))) o
      dual_module_map (free_module r (k CROSS l))
       (s:(K#L->A)->(((K->A)#(L->A)->A)->bool))) /\
    module_isomorphism r
     (tensor_module r (dual_module r (free_module r k),
                       dual_module r (free_module r l)),
      free_module r (k CROSS l))
     ((tc:(((K->A)#(L->A)->A)->bool)->K#L->A) o
      tensor_module_map r
       (dual_module r (free_module r k),dual_module r (free_module r l))
       (free_module r k,free_module r l)
       (\f. RESTRICTION k (\i. f(free_module_basis r k i)))
       (\f. RESTRICTION l (\i. f(free_module_basis r l i))))`
  ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THENL
     [EXISTS_TAC
       `dual_module r
         (free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool)))`;
      EXISTS_TAC
       `tensor_module r (free_module (r:A ring) (k:K->bool),
                         free_module (r:A ring) (l:L->bool))`] THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_DUAL_FREE_MODULE; FINITE_CROSS;
                 MODULE_ISOMORPHISM_DUAL_MODULE_MAP; MODULE_FREE_MODULE;
                 MODULE_ISOMORPHISM_TENSOR_MODULE_MAP; MODULE_DUAL_MODULE];
    ALL_TAC]
 THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c /\ d ==> e <=> b /\ c ==> a /\ d ==> e`]
   MODULE_ISOMORPHISM_CANCEL_LEFT)) THEN
  SIMP_TAC[DUAL_TENSOR_MAP; MODULE_FREE_MODULE] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC `free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool))` THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN(ASSUME_TAC o
    MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM)) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC
     `dual_module r
       (tensor_module r (free_module (r:A ring) (k:K->bool),
                         free_module (r:A ring) (l:L->bool)))` THEN
    ASM_SIMP_TAC[ETA_AX; DUAL_TENSOR_MAP; MODULE_FREE_MODULE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f1:(K->A)->A`; `f2:(L->A)->A`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[o_THM; TENSOR_MODULE_MAP_GEN; MODULE_DUAL_MODULE;
               MODULE_FREE_MODULE; MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  REWRITE_TAC[dual_module_map; RESTRICTION_EXTENSION; FORALL_PAIR_THM;
              IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `j:L`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED; FREE_MODULE_BASIS_IN_FREE_MODULE;
               IN_CROSS] THEN
  SUBGOAL_THEN
   `free_module_basis (r:A ring) ((k:K->bool) CROSS (l:L->bool)) (i,j) =
    (tc:(((K->A)#(L->A)->A)->bool)->K#L->A)
     (pure_tensor r (free_module r k,free_module r l)
       (free_module_basis r k i) (free_module_basis r l j))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; FREE_MODULE_BASIS_CROSS];
    ASM_SIMP_TAC[PURE_TENSOR_IN_CARRIER; DUAL_TENSOR_MAP; MODULE_FREE_MODULE;
                 FREE_MODULE_BASIS_IN_FREE_MODULE]]);;

let MODULE_ISOMORPHISM_DUAL_TENSOR_MAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\
        finite_free_module r M /\ finite_free_module r N
        ==> module_isomorphism r
             (tensor_module r (dual_module r M,dual_module r N),
              dual_module r (tensor_module r (M,N)))
             (dual_tensor_map r (M,N))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_free_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)
                    (X_CHOOSE_THEN `c:C->bool` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `c:C->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `v = \d:C->A. group_sum (FST(N:C group#(A->C->C))) c
                           (\y. SND N (d y) y)` THEN
  ABBREV_TAC
   `u = \d:B->A. group_sum (FST(M:B group#(A->B->B))) b
                           (\x. SND M (d x) x)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `module_isomorphism r
     (dual_module r (tensor_module r (M,N)),
      dual_module r (tensor_module r (free_module r b,free_module r c)))
     (dual_module_map (tensor_module r (free_module r b,free_module r c))
       (tensor_module_map r (free_module r b,free_module r c)
         (M:B group#(A->B->B),N:C group#(A->C->C))
         (u:(B->A)->B) (v:(C->A)->C))) /\
    module_isomorphism r
     (tensor_module r (dual_module r M,dual_module r N),
      dual_module r (tensor_module r (free_module r b,free_module r c)))
     (dual_tensor_map r (free_module r b,free_module r c) o
      tensor_module_map r (dual_module r M,dual_module r N)
       (dual_module r (free_module r b),dual_module r (free_module r c))
       (dual_module_map (free_module r b) u)
       (dual_module_map (free_module r c) v))`
  (fun th -> MATCH_MP_TAC(MATCH_MP (ONCE_REWRITE_RULE
    [TAUT `a /\ b /\ c /\ d ==> e <=> b /\ c ==> a /\ d ==> e`]
    MODULE_ISOMORPHISM_CANCEL_LEFT) th))
  THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_ISOMORPHISM_DUAL_MODULE_MAP THEN
      REWRITE_TAC[MODULE_TENSOR_MODULE];
      MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `tensor_module r (dual_module r (free_module (r:A ring) (b:B->bool)),
                         dual_module r (free_module r (c:C->bool)))` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_DUAL_TENSOR_MAP_FREE]] THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_TENSOR_MODULE_MAP THEN
    ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_FREE_MODULE;
                 MODULE_ISOMORPHISM_DUAL_MODULE_MAP];
    ASM_SIMP_TAC[DUAL_TENSOR_MAP; o_THM; NATURALITY_DUAL_TENSOR_MAP;
                 MODULE_FREE_MODULE; MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]]);;

(* ========================================================================= *)
(* Extension of scalars along a ring homomorphism.                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The tensor product with a module over a second ring. For a ring           *)
(* homomorphism h from r to s, an s-module P and an r-module N,              *)
(* left_tensor_module (r,s) h (P,N) is the tensor product P (x)_r N, with P  *)
(* an r-module through h (restrict_scalars h P), as an s-module: s acts on   *)
(* the left factor, c (p (x) n) = (c p) (x) n. Its underlying r-module is    *)
(* that tensor product, so s-linear maps into or out of it are r-linear maps *)
(* into or out of the tensor product; and the lift of an r-bilinear map b    *)
(* from P and N into an s-module with b (c p) n = c (b p n) is s-linear on   *)
(* it (LEFT_TENSOR_MODULE_LIFT). With P = ring_module s it is the extension  *)
(* of scalars of N, the first properties of which are instances.             *)
(* ------------------------------------------------------------------------- *)

let left_tensor_module = new_definition
 `left_tensor_module (r:A ring,s:B ring) (h:A->B)
                     (P:D group#(B->D->D),N:C group#(A->C->C)) =
        FST(tensor_module r (restrict_scalars h P,N)),
        (\c z. tensor_module_map r (restrict_scalars h P,N)
                                   (restrict_scalars h P,N)
                                   (SND P c) (\x. x) z)`;;

let LEFT_TENSOR_MODULE = prove
 (`!r s (h:A->B) (P:D group#(B->D->D)) (N:C group#(A->C->C)).
        FST(left_tensor_module (r,s) h (P,N)) =
        FST(tensor_module r (restrict_scalars h P,N))`,
  REWRITE_TAC[left_tensor_module]);;

let LEFT_TENSOR_MODULE_ACTION = prove
 (`!r s (h:A->B) (P:D group#(B->D->D)) (N:C group#(A->C->C)) c.
        ring_homomorphism(r,s) h /\ module s P /\ module r N /\
        c IN ring_carrier s
        ==> module_homomorphism r
             (tensor_module r (restrict_scalars h P,N),
              tensor_module r (restrict_scalars h P,N))
             (SND(left_tensor_module (r,s) h (P,N)) c) /\
            (!p n. p IN group_carrier(FST P) /\ n IN group_carrier(FST N)
                   ==> SND(left_tensor_module (r,s) h (P,N)) c
                        (pure_tensor r (restrict_scalars h P,N) p n) =
                       pure_tensor r (restrict_scalars h P,N)
                        (SND P c p) n)`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:B ring`; `h:A->B`] THEN
  ONCE_REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`G:D group`; `e:B->D->D`; `N:C group#(A->C->C)`; `c:B`] THEN
  REWRITE_TAC[left_tensor_module; restrict_scalars; FST; SND; ETA_AX] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `module r (G:D group,\a. (e:B->D->D) ((h:A->B) a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:D group,\a. (e:B->D->D) ((h:A->B) a))`;
    `N:C group#(A->C->C)`; `(G:D group,\a. (e:B->D->D) ((h:A->B) a))`;
    `N:C group#(A->C->C)`; `(e:B->D->D) c`; `\x:C. x`]
   TENSOR_MODULE_MAP_GEN) THEN
  REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
  EXISTS_TAC `s:B ring` THEN ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR]);;

let MODULE_LEFT_TENSOR_MODULE = prove
 (`!r s (h:A->B) (P:D group#(B->D->D)) (N:C group#(A->C->C)).
        ring_homomorphism(r,s) h /\ module s P /\ module r N
        ==> module s (left_tensor_module (r,s) h (P,N))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `P:D group#(B->D->D)`;
                 `N:C group#(A->C->C)`] LEFT_TENSOR_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `m = SND(left_tensor_module (r,s) (h:A->B)
             (P:D group#(B->D->D),N:C group#(A->C->C)))` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `restrict_scalars (h:A->B) (P:D group#(B->D->D))`;
    `N:C group#(A->C->C)`] PURE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[RESTRICT_SCALARS] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[module_def; LEFT_TENSOR_MODULE] THEN REPEAT CONJ_TAC THENL
   [MESON_TAC[MODULE_IMP_ABELIAN_GROUP_GEN; MODULE_TENSOR_MODULE];
    ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
    ASM_MESON_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN;
                  GROUP_HOMOMORPHISM_MUL];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN X_GEN_TAC `b:B` THEN DISCH_TAC;
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN X_GEN_TAC `b:B` THEN DISCH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC
   `tensor_module r (restrict_scalars (h:A->B) (P:D group#(B->D->D)),
                     N:C group#(A->C->C))` THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1; RESTRICT_SCALARS; ETA_AX;
               MODULE_HOMOMORPHISM_GROUP_MUL_GEN; MODULE_HOMOMORPHISM_ID;
               MODULE_TENSOR_MODULE; MODULE_SMUL_GEN; MODULE_ADD_SMUL_GEN;
               MODULE_MUL_SMUL_GEN; MODULE_1_SMUL_GEN] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
  EXISTS_TAC
   `tensor_module r (restrict_scalars (h:A->B) (P:D group#(B->D->D)),
                     N:C group#(A->C->C))` THEN
  ASM_SIMP_TAC[ETA_AX]);;

let LEFT_TENSOR_MODULE_RESTRICT = prove
 (`!r s (h:A->B) (P:D group#(B->D->D)) (N:C group#(A->C->C)) a z.
        ring_homomorphism(r,s) h /\ module s P /\ module r N /\
        a IN ring_carrier r /\
        z IN group_carrier(FST(tensor_module r (restrict_scalars h P,N)))
        ==> SND(left_tensor_module (r,s) h (P,N)) (h a) z =
            SND(tensor_module r (restrict_scalars h P,N)) a z`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:B ring`; `h:A->B`] THEN
  ONCE_REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:D group`; `e:B->D->D`; `N:C group#(A->C->C)`;
                       `a:A`; `z:(D#C->A)->bool`] THEN
  REWRITE_TAC[restrict_scalars; FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(G:D group,e:B->D->D)`;
                 `N:C group#(A->C->C)`; `(h:A->B) a`]
                LEFT_TENSOR_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[restrict_scalars; FST; SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:D group,\a. (e:B->D->D) ((h:A->B) a))`;
                 `N:C group#(A->C->C)`] PURE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(z:(D#C->A)->bool) IN group_carrier(FST(tensor_module r
      ((G:D group,\a. (e:B->D->D) ((h:A->B) a)),N:C group#(A->C->C))))` THEN
  SPEC_TAC(`z:(D#C->A)->bool`,`z:(D#C->A)->bool`) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC `tensor_module r ((G:D group,\a. (e:B->D->D) ((h:A->B) a)),
                               N:C group#(A->C->C))` THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_SCALAR_GEN;
               ETA_AX]);;

let MODULE_HOMOMORPHISM_INTO_LEFT_TENSOR_MODULE = prove
 (`!r s (h:A->B) (P:D group#(B->D->D)) (N:C group#(A->C->C))
     (M:K group#(B->K->K)) f.
        ring_homomorphism(r,s) h /\ module s P /\ module r N /\
        module_homomorphism s (M,left_tensor_module (r,s) h (P,N)) f
        ==> module_homomorphism r
             (restrict_scalars h M,
              tensor_module r (restrict_scalars h P,N)) f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[module_homomorphism; LEFT_TENSOR_MODULE; RESTRICT_SCALARS;
              GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC LEFT_TENSOR_MODULE_RESTRICT THEN
  ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_FROM_LEFT_TENSOR_MODULE = prove
 (`!r s (h:A->B) (P:D group#(B->D->D)) (N:C group#(A->C->C))
     (M:K group#(B->K->K)) g.
        ring_homomorphism(r,s) h /\ module s P /\ module r N /\
        module_homomorphism s (left_tensor_module (r,s) h (P,N),M) g
        ==> module_homomorphism r
             (tensor_module r (restrict_scalars h P,N),
              restrict_scalars h M) g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[module_homomorphism; LEFT_TENSOR_MODULE;
              RESTRICT_SCALARS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `w:(D#C->A)->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `P:D group#(B->D->D)`;
                 `N:C group#(A->C->C)`; `a:A`; `w:(D#C->A)->bool`]
                LEFT_TENSOR_MODULE_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_INTO_RESTRICT_LEFT_TENSOR_MODULE = prove
 (`!r s (h:A->B) (P:D group#(B->D->D)) (N:C group#(A->C->C))
     (M:K group#(A->K->K)) f.
        ring_homomorphism(r,s) h /\ module s P /\ module r N
        ==> (module_homomorphism r
              (M,restrict_scalars h (left_tensor_module (r,s) h (P,N))) f <=>
             module_homomorphism r
              (M,tensor_module r (restrict_scalars h P,N)) f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_TARGET_EQ THEN
  REWRITE_TAC[RESTRICT_SCALARS; LEFT_TENSOR_MODULE] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LEFT_TENSOR_MODULE_RESTRICT THEN
  ASM_REWRITE_TAC[]);;

let LEFT_TENSOR_MODULE_LIFT = prove
 (`!r s (h:A->B) (P:D group#(B->D->D)) (N:C group#(A->C->C))
     (Q:E group#(B->E->E)) b.
        ring_homomorphism(r,s) h /\ module s P /\ module r N /\ module s Q /\
        module_bilinear r (restrict_scalars h P,N,restrict_scalars h Q) b /\
        (!c p n. c IN ring_carrier s /\ p IN group_carrier(FST P) /\
                 n IN group_carrier(FST N)
                 ==> b (SND P c p) n = SND Q c (b p n))
        ==> module_homomorphism s (left_tensor_module (r,s) h (P,N),Q)
             (tensor_lift r (restrict_scalars h P,N)
                          (restrict_scalars h Q) b) /\
            (!p n. p IN group_carrier(FST P) /\ n IN group_carrier(FST N)
                   ==> tensor_lift r (restrict_scalars h P,N)
                         (restrict_scalars h Q) b
                         (pure_tensor r (restrict_scalars h P,N) p n) =
                       b p n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `restrict_scalars (h:A->B) (P:D group#(B->D->D))`;
    `N:C group#(A->C->C)`; `restrict_scalars (h:A->B) (Q:E group#(B->E->E))`;
    `b:D->C->E`] TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_RESTRICT_SCALARS_GEN] THEN
  ABBREV_TAC
   `L = tensor_lift r (restrict_scalars (h:A->B) (P:D group#(B->D->D)),
                       N:C group#(A->C->C))
                      (restrict_scalars h (Q:E group#(B->E->E)))
                      (b:D->C->E)` THEN
  REWRITE_TAC[RESTRICT_SCALARS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[module_homomorphism; LEFT_TENSOR_MODULE] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[RESTRICT_SCALARS];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  X_GEN_TAC `c:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `P:D group#(B->D->D)`;
                 `N:C group#(A->C->C)`; `c:B`] LEFT_TENSOR_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `restrict_scalars (h:A->B) (P:D group#(B->D->D))`;
    `N:C group#(A->C->C)`; `restrict_scalars (h:A->B) (Q:E group#(B->E->E))`;
    `(L:((D#C->A)->bool)->E) o
     SND(left_tensor_module (r,s) (h:A->B) (P:D group#(B->D->D),
                                          N:C group#(A->C->C))) c`;
    `SND(Q:E group#(B->E->E)) c o (L:((D#C->A)->bool)->E)`]
   MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tensor_module r (restrict_scalars (h:A->B)
                  (P:D group#(B->D->D)),N:C group#(A->C->C))` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `restrict_scalars (h:A->B) (Q:E group#(B->E->E))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN THEN
    EXISTS_TAC `s:B ring` THEN ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN];
    REWRITE_TAC[RESTRICT_SCALARS] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MODULE_SMUL_GEN; RESTRICT_SCALARS]]);;

(* ------------------------------------------------------------------------- *)
(* Extension of scalars. base_change_module (r,s) h M is the tensor product  *)
(* s (x)_r M, where s is an r-module through h (algebra_module (r,s) h of    *)
(* Algebra/modules.ml), with s acting on the left factor:                    *)
(* t (c (x) x) = (t c) (x) x; it is the left tensor module of s itself and   *)
(* M, left_tensor_module (r,s) h (ring_module s,M)                           *)
(* (LEFT_TENSOR_MODULE_RING_MODULE). The pure tensor c (x) x is              *)
(* pure_tensor r (algebra_module (r,s) h,M) c x. The extension of scalars is *)
(* an s-module, it depends on h only through the values of h on r, and it is *)
(* trivial when M is. Restricting its scalars along h gives the r-module     *)
(* structure of the tensor product, and x |-> 1 (x) x is r-linear into it.   *)
(* The elements 1 (x) x span it over s; when h is onto every element is of   *)
(* this form, and x |-> 1 (x) x carries the product j t of a set j of        *)
(* scalars and a subset t of M onto the product of h(j) and the image of t.  *)
(* ------------------------------------------------------------------------- *)

let base_change_module = new_definition
 `base_change_module (r:A ring,s:C ring) (h:A->C) (M:B group#(A->B->B)) =
        FST(tensor_module r (algebra_module (r,s) h,M)),
        (\t z. tensor_module_map r (algebra_module (r,s) h,M)
                                   (algebra_module (r,s) h,M)
                                   (ring_mul s t) (\x. x) z)`;;

let BASE_CHANGE_MODULE = prove
 (`!(r:A ring) (s:C ring) (h:A->C) (M:B group#(A->B->B)).
        FST(base_change_module (r,s) h M) =
        FST(tensor_module r (algebra_module (r,s) h,M))`,
  REWRITE_TAC[base_change_module]);;

let LEFT_TENSOR_MODULE_RING_MODULE = prove
 (`!r s (h:A->B) (N:C group#(A->C->C)).
        left_tensor_module (r,s) h (ring_module s,N) =
        base_change_module (r,s) h N`,
  REWRITE_TAC[left_tensor_module; base_change_module; restrict_scalars;
              ring_module; algebra_module; FST; SND; ETA_AX]);;

let BASE_CHANGE_MODULE_ACTION = prove
 (`!r s (h:A->C) G (e:A->B->B) t.
        ring_homomorphism(r,s) h /\ module r (G,e) /\ t IN ring_carrier s
        ==> module_homomorphism r
             (tensor_module r (algebra_module (r,s) h,(G,e)),
              tensor_module r (algebra_module (r,s) h,(G,e)))
             (SND(base_change_module (r,s) h (G,e)) t) /\
            (!c x. c IN ring_carrier s /\ x IN group_carrier G
                   ==> SND(base_change_module (r,s) h (G,e)) t
                        (pure_tensor r (algebra_module (r,s) h,(G,e)) c x) =
                       pure_tensor r (algebra_module (r,s) h,(G,e))
                                     (ring_mul s t c) x)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `ring_module (s:C ring)`;
                 `(G:B group,e:A->B->B)`; `t:C`]
    LEFT_TENSOR_MODULE_ACTION) THEN
  REWRITE_TAC[LEFT_TENSOR_MODULE_RING_MODULE; MODULE_RING_MODULE] THEN
  REWRITE_TAC[restrict_scalars; ring_module; algebra_module; FST; SND;
              ETA_AX; RING_ADDITIVE_GROUP]);;

let BASE_CHANGE_MODULE_ACTION_GEN = MODULE_VAR_RULE BASE_CHANGE_MODULE_ACTION;;

let MODULE_BASE_CHANGE_MODULE = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ module r M
        ==> module s (base_change_module (r,s) h M)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LEFT_TENSOR_MODULE_RING_MODULE] THEN
  MATCH_MP_TAC MODULE_LEFT_TENSOR_MODULE THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE]);;

let BASE_CHANGE_MODULE_EQ = prove
 (`!r s (h:A->C) h' (M:B group#(A->B->B)).
        (!a. a IN ring_carrier r ==> h' a = h a)
        ==> base_change_module (r,s) h' M = base_change_module (r,s) h M`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:C ring`; `h:A->C`; `h':A->C`;
                       `G:B group`; `e:A->B->B`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
     `(ring_additive_group (s:C ring),(\a x. ring_mul s ((h:A->C) a) x))`;
     `(ring_additive_group (s:C ring),(\a x. ring_mul s ((h':A->C) a) x))`;
     `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`]
    (INST_TYPE [`:(B#C->A)->bool`,`:D`] TENSOR_MODULE_SOURCE_EQ)) THEN
  ANTS_TAC THENL [REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[base_change_module; algebra_module; tensor_module_map; th]));;

let BASE_CHANGE_MODULE_TRIVIAL = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        trivial_group(FST M)
        ==> trivial_group(FST(base_change_module (r,s) h M))`,
  SIMP_TAC[base_change_module; FST; TENSOR_MODULE_TRIVIAL_RIGHT]);;

let BASE_CHANGE_MODULE_RESTRICT = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) a z.
        ring_homomorphism(r,s) h /\ module r M /\ a IN ring_carrier r /\
        z IN group_carrier(FST(base_change_module (r,s) h M))
        ==> SND(base_change_module (r,s) h M) (h a) z =
            SND(tensor_module r (algebra_module (r,s) h,M)) a z`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `ring_module (s:C ring)`;
                 `M:B group#(A->B->B)`; `a:A`; `z:(C#B->A)->bool`]
    LEFT_TENSOR_MODULE_RESTRICT) THEN
  REWRITE_TAC[LEFT_TENSOR_MODULE_RING_MODULE; MODULE_RING_MODULE;
              BASE_CHANGE_MODULE] THEN
  REWRITE_TAC[restrict_scalars; ring_module; algebra_module; FST; SND;
              ETA_AX]);;

let MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ module r M
        ==> module_homomorphism r
             (M,restrict_scalars h (base_change_module (r,s) h M))
             (pure_tensor r (algebra_module (r,s) h,M) (ring_1 s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `ring_module(s:C ring)`;
    `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
    `pure_tensor r (algebra_module (r,s) (h:A->C),M:B group#(A->B->B))
                   (ring_1 s)`]
   MODULE_HOMOMORPHISM_INTO_RESTRICT_LEFT_TENSOR_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; LEFT_TENSOR_MODULE_RING_MODULE;
                  ISPEC `r:A ring` RESTRICT_SCALARS_RING_MODULE] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PURE_TENSOR; MODULE_ALGEBRA_MODULE;
               ALGEBRA_MODULE; RING_1]);;

let BASE_CHANGE_UNIT_IN_CARRIER = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) x.
        pure_tensor r (algebra_module (r,s) h,M) (ring_1 s) x IN
        group_carrier(FST(base_change_module (r,s) h M))`,
  REWRITE_TAC[BASE_CHANGE_MODULE; PURE_TENSOR_IN_CARRIER]);;

let BASE_CHANGE_MODULE_SPAN_UNIT = prove
 (`!(r:A ring) (s:C ring) h G (e:A->B->B).
        ring_homomorphism(r,s) h /\ module r (G,e)
        ==> module_span s (base_change_module (r,s) h (G,e))
             (IMAGE (pure_tensor r (algebra_module (r,s) h,(G,e)) (ring_1 s))
                    (group_carrier G)) =
            group_carrier(FST(base_change_module (r,s) h (G,e)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
    MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  REWRITE_TAC[FST; RESTRICT_SCALARS] THEN DISCH_TAC THEN
  ABBREV_TAC
   `sp = module_span s
          (base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B))
          (IMAGE (pure_tensor r (algebra_module (r,s) h,(G,e)) (ring_1 s))
                 (group_carrier G))` THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> pure_tensor r (algebra_module (r,s) (h:A->C),(G:B group,e:A->B->B))
                          (ring_1 s) x IN sp`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "sp" THEN
    MATCH_MP_TAC MODULE_SPAN_INC_GEN THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule s (base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B)) sp`
  MP_TAC THENL
   [EXPAND_TAC "sp" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE];
    REWRITE_TAC[submodule; BASE_CHANGE_MODULE] THEN STRIP_TAC] THEN
  REWRITE_TAC[BASE_CHANGE_MODULE] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC TENSOR_MODULE_INDUCT THEN
  ASM_REWRITE_TAC[submodule] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `w:(C#B->A)->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`;
                   `a:A`; `w:(C#B->A)->bool`] BASE_CHANGE_MODULE_RESTRICT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[BASE_CHANGE_MODULE] THEN
      ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; FST] THEN
    MAP_EVERY X_GEN_TAC [`c:C`; `x:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`;
                   `e:A->B->B`; `c:C`] BASE_CHANGE_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_1 s:C`; `x:B`] o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

let CARRIER_BASE_CHANGE_MODULE_RING_EPIMORPHISM = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ring_epimorphism(r,s) h /\ module r M
        ==> group_carrier(FST(base_change_module (r,s) h M)) =
            IMAGE (pure_tensor r (algebra_module (r,s) h,M) (ring_1 s))
                  (group_carrier(FST M))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "onto") o
    GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                 `M:B group#(A->B->B)`] PURE_TENSOR_BILINEAR_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                 `M:B group#(A->B->B)`] MODULE_HOMOMORPHISM_PURE_TENSOR) THEN
  ASM_REWRITE_TAC[ALGEBRA_MODULE] THEN
  DISCH_THEN(ASSUME_TAC o C MATCH_MP (ISPEC `s:C ring` RING_1) o
    CONJUNCT2) THEN
  STRIP_TAC THEN REWRITE_TAC[BASE_CHANGE_MODULE] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC TENSOR_MODULE_INDUCT THEN
    ASM_SIMP_TAC[REWRITE_RULE[group_image] SUBMODULE_GROUP_IMAGE_GEN] THEN
    REWRITE_TAC[ALGEBRA_MODULE] THEN REMOVE_THEN "onto" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `SND (M:B group#(A->B->B)) a y` THEN
    SUBGOAL_THEN `(h:A->C) a = ring_mul s (h a) (ring_1 s)` SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_MUL_RID; RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SIMP_TAC[RING_1; MODULE_SMUL_GEN]];
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RING_1]]);;

let BASE_CHANGE_MODULE_RING_EPIMORPHISM = prove
 (`!r s (h:A->C) G (e:A->B->B) z.
        ring_epimorphism(r,s) h /\ module r (G,e) /\
        z IN group_carrier(FST(base_change_module (r,s) h (G,e)))
        ==> ?x. x IN group_carrier G /\
                z = pure_tensor r (algebra_module (r,s) h,(G,e))
                  (ring_1 s) x`,
  REWRITE_TAC[IMP_CONJ] THEN
  SIMP_TAC[CARRIER_BASE_CHANGE_MODULE_RING_EPIMORPHISM; IN_IMAGE; FST] THEN
  MESON_TAC[]);;

let BASE_CHANGE_MODULE_IDEAL_PRODUCT = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) j t.
        ring_epimorphism(r,s) h /\ module r M /\ j SUBSET ring_carrier r /\
        t SUBSET group_carrier(FST M)
        ==> module_ideal_product s (base_change_module (r,s) h M) (IMAGE h j)
             (IMAGE (pure_tensor r (algebra_module (r,s) h,M) (ring_1 s))
                    t) =
            IMAGE (pure_tensor r (algebra_module (r,s) h,M) (ring_1 s))
                  (module_ideal_product r M j t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[MODULE_IDEAL_PRODUCT_RING_EPIMORPHISM] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT]);;

(* ------------------------------------------------------------------------- *)
(* The universal property. An r-linear map f from M to an s-module (P,g),    *)
(* seen as the r-module (P,\a. g (h a)) = restrict_scalars h (P,g), extends  *)
(* uniquely to an s-linear map on the extension of scalars, which sends      *)
(* c (x) x to c f(x): it is the lift of (c,x) |-> c f(x) (BASE_CHANGE_LIFT,  *)
(* BASE_CHANGE_MODULE_UNIVERSAL). So s-linear maps out of the extension of   *)
(* scalars are determined by their values on the elements 1 (x) x.           *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_LIFT = prove
 (`!r s (h:A->C) G (e:A->B->B) P (g:C->D->D) f.
        ring_homomorphism(r,s) h /\ module r (G,e) /\ module s (P,g) /\
        module_homomorphism r ((G,e),(P,\a. g (h a))) f
        ==> module_homomorphism s (base_change_module (r,s) h (G,e),(P,g))
             (tensor_lift r (algebra_module (r,s) h,(G,e)) (P,\a. g (h a))
                          (\c x. g c (f x))) /\
            (!c x. c IN ring_carrier s /\ x IN group_carrier G
                   ==> tensor_lift r (algebra_module (r,s) h,(G,e))
                                     (P,\a. g (h a)) (\c x. g c (f x))
                         (pure_tensor r (algebra_module (r,s) h,(G,e)) c x) =
                       g c (f x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `ring_module(s:C ring)`;
                 `(G:B group,e:A->B->B)`; `(P:D group,g:C->D->D)`;
                 `\c x. (g:C->D->D) c ((f:B->D) x)`]
    LEFT_TENSOR_MODULE_LIFT) THEN
  REWRITE_TAC[LEFT_TENSOR_MODULE_RING_MODULE; MODULE_RING_MODULE] THEN
  REWRITE_TAC[RESTRICT_SCALARS_PAIR; GSYM(SPEC `r:A ring`
    RESTRICT_SCALARS_RING_MODULE)] THEN
  REWRITE_TAC[RESTRICT_SCALARS; RING_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [module_homomorphism]) THEN
  REWRITE_TAC[FST; SND; GROUP_HOMOMORPHISM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier r ==> (h:A->C) a IN ring_carrier s`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[MODULE_BILINEAR_GEN; RESTRICT_SCALARS; RING_MODULE;
              RING_ADDITIVE_GROUP; FST; SND] THEN
  MODULE_ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
  ASM_SIMP_TAC[]);;

let BASE_CHANGE_LIFT_GEN =
  REWRITE_RULE[GSYM restrict_scalars] (MODULE_VAR_RULE BASE_CHANGE_LIFT);;

let BASE_CHANGE_LIFT_EXISTS = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) (N:D group#(C->D->D)) f.
        ring_homomorphism(r,s) h /\ module r M /\ module s N /\
        module_homomorphism r (M,restrict_scalars h N) f
        ==> ?t. module_homomorphism s (base_change_module (r,s) h M,N) t /\
                !c x. c IN ring_carrier s /\ x IN group_carrier(FST M)
                      ==> t(pure_tensor r (algebra_module (r,s) h,M) c x) =
                          SND N c (f x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP BASE_CHANGE_LIFT_GEN) THEN
  MESON_TAC[]);;

let MODULE_HOMOMORPHISM_BASE_CHANGE_RESTRICT = prove
 (`!r s (h:A->C) G (e:A->B->B) P (g:C->D->D) k.
        ring_homomorphism(r,s) h /\ module r (G,e) /\
        module_homomorphism s (base_change_module (r,s) h (G,e),(P,g)) k
        ==> module_homomorphism r
             (tensor_module r (algebra_module (r,s) h,(G,e)),(P,\a. g (h a)))
             k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `ring_module(s:C ring)`;
                 `(G:B group,e:A->B->B)`; `(P:D group,g:C->D->D)`;
                 `k:((C#B->A)->bool)->D`]
    MODULE_HOMOMORPHISM_FROM_LEFT_TENSOR_MODULE) THEN
  ASM_REWRITE_TAC[LEFT_TENSOR_MODULE_RING_MODULE; MODULE_RING_MODULE] THEN
  REWRITE_TAC[restrict_scalars; ring_module; algebra_module; ETA_AX]);;

let MODULE_HOMOMORPHISMS_EQ_FROM_BASE_CHANGE_MODULE = prove
 (`!r s (h:A->C) G (e:A->B->B) P (g:C->D->D) k k'.
        ring_homomorphism(r,s) h /\ module r (G,e) /\
        module_homomorphism s (base_change_module (r,s) h (G,e),(P,g)) k /\
        module_homomorphism s (base_change_module (r,s) h (G,e),(P,g)) k' /\
        (!x. x IN group_carrier G
             ==> k(pure_tensor r (algebra_module (r,s) h,(G,e))
                                 (ring_1 s) x) =
                 k'(pure_tensor r (algebra_module (r,s) h,(G,e))
                                  (ring_1 s) x))
        ==> !z. z IN group_carrier(FST(base_change_module (r,s) h (G,e)))
                ==> k z = k' z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`]
    BASE_CHANGE_MODULE_SPAN_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(MODULE_VAR_RULE MODULE_HOMOMORPHISMS_EQ_ON_SPAN) THEN
  EXISTS_TAC `(P:D group,g:C->D->D)` THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; IMP_CONJ; FORALL_IN_IMAGE]);;

let MODULE_HOMOMORPHISMS_EQ_FROM_BASE_CHANGE_MODULE_GEN =
  MODULE_VAR_RULE MODULE_HOMOMORPHISMS_EQ_FROM_BASE_CHANGE_MODULE;;

let BASE_CHANGE_MODULE_UNIVERSAL = prove
 (`!r s (h:A->C) G (e:A->B->B) P (g:C->D->D) f.
        ring_homomorphism(r,s) h /\ module r (G,e) /\ module s (P,g) /\
        module_homomorphism r ((G,e),(P,\a. g (h a))) f
        ==> ?k. module_homomorphism s
                  (base_change_module (r,s) h (G,e),(P,g)) k /\
                (!x. x IN group_carrier G
                     ==> k(pure_tensor r (algebra_module (r,s) h,(G,e))
                                         (ring_1 s) x) = f x) /\
                (!k'. module_homomorphism s
                       (base_change_module (r,s) h (G,e),(P,g)) k' /\
                      (!x. x IN group_carrier G
                           ==> k'(pure_tensor r (algebra_module (r,s) h,(G,e))
                                                (ring_1 s) x) = f x)
                      ==> !z. z IN group_carrier
                                      (FST(base_change_module (r,s) h (G,e)))
                              ==> k' z = k z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`;
                 `e:A->B->B`; `P:D group`; `g:C->D->D`; `f:B->D`]
    BASE_CHANGE_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `L = tensor_lift r (algebra_module (r,s) (h:A->C),(G:B group,e:A->B->B))
         (P:D group,\a. (g:C->D->D) (h a)) (\c x. g c ((f:B->D) x))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `ring_1 s:C`)) THEN
  MODULE_ASM_SIMP_TAC[RING_1] THEN DISCH_TAC THEN
  EXISTS_TAC `L:((C#B->A)->bool)->D` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `k:((C#B->A)->bool)->D` THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_BASE_CHANGE_MODULE THEN
  MAP_EVERY EXISTS_TAC [`P:D group`; `g:C->D->D`] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Functoriality. An r-linear map u from M to M' induces the s-linear map    *)
(* base_change_map (r,s) h (M,M') u, which sends c (x) x to c (x) u x. It    *)
(* depends on u only through its values on M, respects identities and        *)
(* composition, takes a composite that is zero to zero, and takes            *)
(* epimorphisms to epimorphisms and isomorphisms to isomorphisms; so the     *)
(* extensions of scalars of isomorphic modules are isomorphic.               *)
(* ------------------------------------------------------------------------- *)

let base_change_map = new_definition
 `base_change_map (r:A ring,s:C ring) (h:A->C)
                  ((M:B group#(A->B->B)),(M':D group#(A->D->D))) (u:B->D) =
        tensor_module_map r (algebra_module (r,s) h,M)
                            (algebra_module (r,s) h,M') (\c. c) u`;;

let BASE_CHANGE_MAP = prove
 (`!r s (h:A->C) G (e:A->B->B) G' (e':A->D->D) u.
        ring_homomorphism(r,s) h /\ module r (G,e) /\ module r (G',e') /\
        module_homomorphism r ((G,e),(G',e')) u
        ==> module_homomorphism s
             (base_change_module (r,s) h (G,e),
              base_change_module (r,s) h (G',e'))
             (base_change_map (r,s) h ((G,e),(G',e')) u) /\
            (!c x. c IN ring_carrier s /\ x IN group_carrier G
                   ==> base_change_map (r,s) h ((G,e),(G',e')) u
                        (pure_tensor r (algebra_module (r,s) h,(G,e)) c x) =
                       pure_tensor r (algebra_module (r,s) h,(G',e')) c
                                     (u x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r,s) (h:A->C)`; `(G:B group,e:A->B->B)`;
    `algebra_module (r,s) (h:A->C)`; `(G':D group,e':A->D->D)`; `\c:C. c`;
    `u:B->D`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_HOMOMORPHISM_ID;
               GSYM base_change_map] THEN
  REWRITE_TAC[ALGEBRA_MODULE; FST] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m") ASSUME_TAC) THEN
  ASM_REWRITE_TAC[module_homomorphism; BASE_CHANGE_MODULE] THEN CONJ_TAC THENL
   [USE_THEN "m" (ACCEPT_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN);
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  X_GEN_TAC `t:C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `(G':D group,e':A->D->D)`;
                 `t:C`] BASE_CHANGE_MODULE_ACTION_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`;
                 `t:C`] BASE_CHANGE_MODULE_ACTION_GEN) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a") ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a'") ASSUME_TAC) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC
   `tensor_module r (algebra_module (r,s) (h:A->C),
                     (G':D group,e':A->D->D))` THEN
  ASM_SIMP_TAC[ALGEBRA_MODULE; FST; RING_MUL] THEN CONJ_TAC THENL
   [USE_THEN "a" (fun th -> USE_THEN "m" (fun th' -> ACCEPT_TAC
     (MATCH_MP MODULE_HOMOMORPHISM_COMPOSE_ALT (CONJ th th'))));
    USE_THEN "m" (fun th -> USE_THEN "a'" (fun th' -> ACCEPT_TAC
     (MATCH_MP MODULE_HOMOMORPHISM_COMPOSE_ALT (CONJ th th'))))]);;

let BASE_CHANGE_MAP_EQ = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) (N:D group#(A->D->D)) u u'.
        (!x. x IN group_carrier(FST M) ==> u x = u' x)
        ==> base_change_map (r,s) h (M,N) u =
            base_change_map (r,s) h (M,N) u'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[base_change_map; tensor_module_map] THEN
  MATCH_MP_TAC TENSOR_LIFT_EQ THEN ASM_SIMP_TAC[]);;

let BASE_CHANGE_MAP_ID = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) w.
        w IN group_carrier(FST(base_change_module (r,s) h M))
        ==> base_change_map (r,s) h (M,M) (\x. x) w = w`,
  SIMP_TAC[base_change_map; BASE_CHANGE_MODULE; tensor_module_map; ETA_AX;
           TENSOR_LIFT_PURE_TENSOR]);;

let BASE_CHANGE_MAP_COMPOSE = prove
 (`!r s (h:A->C) (M1:B group#(A->B->B)) (M2:D group#(A->D->D))
     (M3:E group#(A->E->E)) u v.
        ring_homomorphism(r,s) h /\
        module r M1 /\ module r M2 /\
        module_homomorphism r (M1,M2) u /\ module_homomorphism r (M2,M3) v
        ==> !w. w IN group_carrier(FST(base_change_module (r,s) h M1))
                ==> base_change_map (r,s) h (M1,M3) (v o u) w =
                    base_change_map (r,s) h (M2,M3) v
                     (base_change_map (r,s) h (M1,M2) u w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[base_change_map; BASE_CHANGE_MODULE] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:C ring) h`; `M1:B group#(A->B->B)`;
    `algebra_module (r:A ring,s:C ring) h`; `M2:D group#(A->D->D)`;
    `algebra_module (r:A ring,s:C ring) h`; `M3:E group#(A->E->E)`;
    `\c:C. c`; `u:B->D`; `\c:C. c`; `v:D->E`] TENSOR_MODULE_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_HOMOMORPHISM_ID] THEN
  REWRITE_TAC[o_DEF]);;

let BASE_CHANGE_MAP_COMPOSE_ZERO = prove
 (`!r s (h:A->C) (M1:B group#(A->B->B)) (M2:D group#(A->D->D))
     (M3:E group#(A->E->E)) u v.
        ring_homomorphism(r,s) h /\
        module r M1 /\ module r M2 /\
        module_homomorphism r (M1,M2) u /\ module_homomorphism r (M2,M3) v /\
        (!x. x IN group_carrier(FST M1) ==> v(u x) = group_id(FST M3))
        ==> !w. w IN group_carrier(FST(base_change_module (r,s) h M1))
                ==> base_change_map (r,s) h (M2,M3) v
                     (base_change_map (r,s) h (M1,M2) u w) =
                    group_id(FST(base_change_module (r,s) h M3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[base_change_map; BASE_CHANGE_MODULE] THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th)
    with Failure _ -> ALL_TAC) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC
   `tensor_module r (algebra_module (r:A ring,s:C ring) h,
                     M3:E group#(A->E->E))` THEN
  ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_ALGEBRA_MODULE;
               MODULE_HOMOMORPHISM_ID; MODULE_HOMOMORPHISM_ZERO;
               MODULE_TENSOR_MODULE; PURE_TENSOR_ZERO_GEN] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
  EXISTS_TAC
   `tensor_module r (algebra_module (r:A ring,s:C ring) h,
                     M2:D group#(A->D->D))` THEN
  ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_ALGEBRA_MODULE;
               MODULE_HOMOMORPHISM_ID; ETA_AX]);;

let MODULE_EPIMORPHISM_BASE_CHANGE_MAP = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) (M':D group#(A->D->D)) u.
        ring_homomorphism(r,s) h /\ module r M /\
        module_epimorphism r (M,M') u
        ==> module_epimorphism s
             (base_change_module (r,s) h M,base_change_module (r,s) h M')
             (base_change_map (r,s) h (M,M') u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module r (M':D group#(A->D->D))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE]; ALL_TAC] THEN
  REWRITE_TAC[module_epimorphism] THEN CONJ_TAC THENL
   [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `s:C ring`; `h:A->C`;
      `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
      `FST(M':D group#(A->D->D))`; `SND(M':D group#(A->D->D))`; `u:B->D`]
     BASE_CHANGE_MAP)) THEN
    ASM_SIMP_TAC[MODULE_EPIMORPHISM_IMP_HOMOMORPHISM];
    REWRITE_TAC[base_change_map; BASE_CHANGE_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                   `M:B group#(A->B->B)`; `algebra_module (r,s) (h:A->C)`;
                   `M':D group#(A->D->D)`; `\c:C. c`; `u:B->D`]
           MODULE_EPIMORPHISM_TENSOR_MODULE_MAP) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
    REWRITE_TAC[module_epimorphism; group_epimorphism; IMAGE_ID;
                MODULE_HOMOMORPHISM_ID; GROUP_HOMOMORPHISM_ID] THEN
    SIMP_TAC[]]);;

let MODULE_ISOMORPHISM_BASE_CHANGE_MAP = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) (N:D group#(A->D->D)) f.
        ring_homomorphism(r,s) h /\ module r M /\
        module_isomorphism r (M,N) f
        ==> module_isomorphism s
             (base_change_module (r,s) h M,base_change_module (r,s) h N)
             (base_change_map (r,s) h (M,N) f)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `G':D group`; `e':A->D->D`; `f:B->D`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `module r (G':D group,e':A->D->D)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE; MODULE_ISOMORPHISM_IMP_EPIMORPHISM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM;
               MODULE_BASE_CHANGE_MODULE] THEN
  REWRITE_TAC[BASE_CHANGE_MODULE] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`;
                   `e:A->B->B`; `G':D group`; `e':A->D->D`; `f:B->D`]
      BASE_CHANGE_MAP) THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    REWRITE_TAC[base_change_map] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `algebra_module (r:A ring,s:C ring) h`;
      `(G:B group,e:A->B->B)`; `algebra_module (r:A ring,s:C ring) h`;
      `(G':D group,e':A->D->D)`; `\c:C. c`; `f:B->D`]
     MODULE_ISOMORPHISM_TENSOR_MODULE_MAP) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_ISOMORPHISM_ID;
                 MODULE_ISOMORPHISM_GROUP_ISOMORPHISM;
                 MODULE_TENSOR_MODULE]]);;

let ISOMORPHIC_BASE_CHANGE_MODULES = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) (N:D group#(A->D->D)).
        ring_homomorphism(r,s) h /\ module r M /\ isomorphic_module r (M,N)
        ==> isomorphic_module s (base_change_module (r,s) h M,
                                 base_change_module (r,s) h N)`,
  REWRITE_TAC[isomorphic_module] THEN
  MESON_TAC[MODULE_ISOMORPHISM_BASE_CHANGE_MAP]);;

(* ------------------------------------------------------------------------- *)
(* Semilinear tensor maps. For a ring homomorphism h from r to r' and        *)
(* h-semilinear maps u from M to M' and v from N to N' (module homomorphisms *)
(* into restrict_scalars h M' and restrict_scalars h N'),                    *)
(* semilinear_tensor_map (r,r') h (M,N) (M',N') u v is the h-semilinear map  *)
(* from M (x)_r N to M' (x)_r' N' that sends x (x) y to u x (x) v y, and the *)
(* only additive map with these values. tensor_module_map is the case of the *)
(* identity of r. The identity and composition laws follow.                  *)
(* ------------------------------------------------------------------------- *)

let semilinear_tensor_map = new_definition
 `semilinear_tensor_map (r:A ring,r':K ring) (h:A->K)
     ((M:B group#(A->B->B)),(N:C group#(A->C->C)))
     ((M':D group#(K->D->D)),(N':E group#(K->E->E))) (u:B->D) (v:C->E) =
        tensor_lift r (M,N) (restrict_scalars h (tensor_module r' (M',N')))
                    (\x y. pure_tensor r' (M',N') (u x) (v y))`;;

let SEMILINEAR_TENSOR_MAP = prove
 (`!r r' (h:A->K) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (M':D group#(K->D->D)) (N':E group#(K->E->E)) u v.
        ring_homomorphism(r,r') h /\
        module r M /\ module r N /\
        module_homomorphism r (M,restrict_scalars h M') u /\
        module_homomorphism r (N,restrict_scalars h N') v
        ==> module_homomorphism r
             (tensor_module r (M,N),
              restrict_scalars h (tensor_module r' (M',N')))
             (semilinear_tensor_map (r,r') h (M,N) (M',N') u v) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                   ==> semilinear_tensor_map (r,r') h (M,N) (M',N') u v
                        (pure_tensor r (M,N) x y) =
                       pure_tensor r' (M',N') (u x) (v y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[semilinear_tensor_map] THEN
  MATCH_MP_TAC TENSOR_LIFT_GEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[MODULE_RESTRICT_SCALARS_GEN; MODULE_TENSOR_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (h:A->K) a IN ring_carrier r'`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS; group_homomorphism; SUBSET;
    FORALL_IN_IMAGE]) THEN
  ASM_SIMP_TAC[MODULE_BILINEAR_GEN; RESTRICT_SCALARS;
               PURE_TENSOR_BILINEAR_GEN]);;

let SEMILINEAR_TENSOR_MAP_UNIQUE = prove
 (`!r r' (h:A->K) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (M':D group#(K->D->D)) (N':E group#(K->E->E)) u v t.
        module_homomorphism r
         (tensor_module r (M,N),
          restrict_scalars h (tensor_module r' (M',N'))) t /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> t(pure_tensor r (M,N) x y) =
                   pure_tensor r' (M',N') (u x) (v y))
        ==> !z. z IN group_carrier(FST(tensor_module r (M,N)))
                ==> t z = semilinear_tensor_map (r,r') h (M,N) (M',N') u v z`,
  REWRITE_TAC[semilinear_tensor_map; TENSOR_LIFT_UNIQUE]);;

let SEMILINEAR_TENSOR_MAP_EXISTS = prove
 (`!(r:A ring) (r':K ring) h (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (M':D group#(K->D->D)) (N':E group#(K->E->E)) u v.
        ring_homomorphism(r,r') h /\
        module r M /\ module r N /\
        module_homomorphism r (M,restrict_scalars h M') u /\
        module_homomorphism r (N,restrict_scalars h N') v
        ==> ?t. module_homomorphism r
                 (tensor_module r (M,N),
                  restrict_scalars h (tensor_module r' (M',N'))) t /\
                (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                       ==> t(pure_tensor r (M,N) x y) =
                           pure_tensor r' (M',N') (u x) (v y)) /\
                (!t'. group_homomorphism
                       (FST(tensor_module r (M,N)),
                        FST(tensor_module r' (M',N'))) t' /\
                      (!x y. x IN group_carrier(FST M) /\
                             y IN group_carrier(FST N)
                             ==> t'(pure_tensor r (M,N) x y) =
                                 pure_tensor r' (M',N') (u x) (v y))
                      ==> !z. z IN group_carrier(FST(tensor_module r (M,N)))
                              ==> t' z = t z)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `semilinear_tensor_map (r:A ring,r':K ring) (h:A->K)
      (M:B group#(A->B->B),N:C group#(A->C->C))
      (M':D group#(K->D->D),N':E group#(K->E->E)) (u:B->D) (v:C->E)` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r':K ring`; `h:A->K`; `M:B group#(A->B->B)`;
    `N:C group#(A->C->C)`; `M':D group#(K->D->D)`; `N':E group#(K->E->E)`;
    `u:B->D`; `v:C->E`] SEMILINEAR_TENSOR_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN
              ASSUME_TAC(REWRITE_RULE[restrict_scalars; FST]
               (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th)))
   ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t':((B#C->A)->bool)->((D#E->K)->bool)` THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE THEN
  EXISTS_TAC
   `FST(tensor_module r' (M':D group#(K->D->D),N':E group#(K->E->E)))` THEN
  ASM_SIMP_TAC[ETA_AX]);;

let TENSOR_MODULE_MAP_SEMILINEAR = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) u v.
        tensor_module_map r (M,N) (M',N') u v =
        semilinear_tensor_map (r,r) (\a. a) (M,N) (M',N') u v`,
  REWRITE_TAC[FORALL_PAIR_THM; tensor_module_map; semilinear_tensor_map;
              RESTRICT_SCALARS_ID]);;

let SEMILINEAR_TENSOR_MAP_ID = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) z.
        z IN group_carrier(FST(tensor_module r (M,N)))
        ==> semilinear_tensor_map (r,r) (\a. a) (M,N) (M,N)
              (\x. x) (\y. y) z = z`,
  REWRITE_TAC[GSYM TENSOR_MODULE_MAP_SEMILINEAR] THEN
  MATCH_ACCEPT_TAC TENSOR_MODULE_MAP_ID);;

let SEMILINEAR_TENSOR_MAP_COMPOSE = prove
 (`!r r' r'' (h:A->K) (h':K->L) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (M':D group#(K->D->D)) (N':E group#(K->E->E))
    (M'':P group#(L->P->P)) (N'':Q group#(L->Q->Q)) u v u' v'.
        ring_homomorphism(r,r') h /\ ring_homomorphism(r',r'') h' /\
        module r M /\ module r N /\ module r' M' /\ module r' N' /\
        module_homomorphism r (M,restrict_scalars h M') u /\
        module_homomorphism r (N,restrict_scalars h N') v /\
        module_homomorphism r' (M',restrict_scalars h' M'') u' /\
        module_homomorphism r' (N',restrict_scalars h' N'') v'
        ==> !z. z IN group_carrier(FST(tensor_module r (M,N)))
                ==> semilinear_tensor_map (r,r'') (h' o h) (M,N) (M'',N'')
                      (u' o u) (v' o v) z =
                    semilinear_tensor_map (r',r'') h' (M',N') (M'',N'') u' v'
                     (semilinear_tensor_map (r,r') h (M,N) (M',N') u v z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':K ring`; `h:A->K`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `M':D group#(K->D->D)`;
                 `N':E group#(K->E->E)`; `u:B->D`; `v:C->E`]
    SEMILINEAR_TENSOR_MAP) THEN
  MP_TAC(ISPECL [`r':K ring`; `r'':L ring`; `h':K->L`;
                 `M':D group#(K->D->D)`; `N':E group#(K->E->E)`;
                 `M'':P group#(L->P->P)`; `N'':Q group#(L->Q->Q)`;
                 `u':D->P`; `v':E->Q`]
    SEMILINEAR_TENSOR_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  GEN_REWRITE_TAC (BINDER_CONV o RAND_CONV) [EQ_SYM_EQ] THEN
  GEN_REWRITE_TAC (BINDER_CONV o RAND_CONV o LAND_CONV) [GSYM o_THM] THEN
  GEN_REWRITE_TAC (BINDER_CONV o RAND_CONV o RAND_CONV o RATOR_CONV)
   [semilinear_tensor_map] THEN
  MATCH_MP_TAC TENSOR_LIFT_UNIQUE THEN CONJ_TAC THENL
   [REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS_COMPOSE THEN
    MAP_EVERY EXISTS_TAC
     [`r':K ring`;
      `tensor_module r' (M':D group#(K->D->D),N':E group#(K->E->E))`] THEN
    ASM_REWRITE_TAC[];
    EVERY_ASSUM(fun th -> try ASSUME_TAC(REWRITE_RULE[RESTRICT_SCALARS]
     (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th))
     with Failure _ -> ALL_TAC) THEN
    ASM_SIMP_TAC[o_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Base change along a square of rings. Let h from r to s, h' from r' to s', *)
(* p from r to r' and q from s to s' be ring homomorphisms with              *)
(* q o h = h' o p on r. For a p-semilinear map f from M to M',               *)
(* semilinear_base_change_map (r,s) (r',s') (h,h') (p,q) (M,M') f sends      *)
(* c (x) x to q c (x) f x and is q-semilinear from s (x)_r M to              *)
(* s' (x)_r' M'; it is the only additive map with these values, and it       *)
(* respects identities and composition. base_change_map is the case of the   *)
(* identity square.                                                          *)
(* ------------------------------------------------------------------------- *)

let semilinear_base_change_map = new_definition
 `semilinear_base_change_map (r:A ring,s:C ring) (r':K ring,s':L ring)
       (h:A->C,h':K->L) (p:A->K,q:C->L)
       ((M:B group#(A->B->B)),(M':D group#(K->D->D))) (f:B->D) =
        semilinear_tensor_map (r,r') p (algebra_module (r,s) h,M)
                              (algebra_module (r',s') h',M') q f`;;

let SEMILINEAR_BASE_CHANGE_MAP = prove
 (`!r s r' s' (h:A->C) (h':K->L) (p:A->K) (q:C->L)
    (M:B group#(A->B->B)) (M':D group#(K->D->D)) f.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r',s') h' /\
        ring_homomorphism(r,r') p /\ ring_homomorphism(s,s') q /\
        (!a. a IN ring_carrier r ==> q(h a) = h'(p a)) /\
        module r M /\ module r' M' /\
        module_homomorphism r (M,restrict_scalars p M') f
        ==> module_homomorphism s
             (base_change_module (r,s) h M,
              restrict_scalars q (base_change_module (r',s') h' M'))
             (semilinear_base_change_map (r,s) (r',s') (h,h') (p,q)
               (M,M') f) /\
            (!c x. c IN ring_carrier s /\ x IN group_carrier(FST M)
                   ==> semilinear_base_change_map (r,s) (r',s') (h,h') (p,q)
                         (M,M') f
                         (pure_tensor r (algebra_module (r,s) h,M) c x) =
                       pure_tensor r' (algebra_module (r',s') h',M')
                                     (q c) (f x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[RESTRICT_SCALARS] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  SUBGOAL_THEN `!c. c IN ring_carrier s ==> (q:C->L) c IN ring_carrier s'`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r':K ring`; `p:A->K`; `algebra_module (r:A ring,s:C ring) h`;
    `M:B group#(A->B->B)`; `algebra_module (r':K ring,s':L ring) h'`;
    `M':D group#(K->D->D)`; `q:C->L`; `f:B->D`] SEMILINEAR_TENSOR_MAP) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; GSYM semilinear_base_change_map;
               MODULE_HOMOMORPHISM_ALGEBRA_MODULE_SEMILINEAR] THEN
  REWRITE_TAC[ALGEBRA_MODULE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t") ASSUME_TAC) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS;
                  BASE_CHANGE_MODULE] THEN
  CONJ_TAC THENL
   [USE_THEN "t" (MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[RESTRICT_SCALARS];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  X_GEN_TAC `a:C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r':K ring`; `s':L ring`; `h':K->L`; `M':D group#(K->D->D)`;
                 `(q:C->L) a`] BASE_CHANGE_MODULE_ACTION_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `M:B group#(A->B->B)`;
                 `a:C`] BASE_CHANGE_MODULE_ACTION_GEN) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a") ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> LABEL_TAC "a'"
   (MATCH_MP MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN
     (CONJ (ASSUME `ring_homomorphism(r:A ring,r':K ring) p`) th)))
   ASSUME_TAC) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THEN
  EXISTS_TAC
   `restrict_scalars (p:A->K)
     (tensor_module r' (algebra_module (r':K ring,s':L ring) h',
                        M':D group#(K->D->D)))` THEN
  ASM_SIMP_TAC[ALGEBRA_MODULE; RING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL
    (ASSUME `ring_homomorphism(s:C ring,s':L ring) q`)] THEN
  CONJ_TAC THENL
   [USE_THEN "a" (fun th -> USE_THEN "t" (fun th' -> ACCEPT_TAC
     (MATCH_MP MODULE_HOMOMORPHISM_COMPOSE_ALT (CONJ th th'))));
    USE_THEN "t" (fun th -> USE_THEN "a'" (fun th' -> ACCEPT_TAC
     (MATCH_MP MODULE_HOMOMORPHISM_COMPOSE_ALT (CONJ th th'))))]);;

let SEMILINEAR_BASE_CHANGE_MAP_EXISTS = prove
 (`!(r:A ring) (r':K ring) (s:C ring) (s':L ring) h h' p q
    (M:B group#(A->B->B)) (M':D group#(K->D->D)) f.
        ring_homomorphism(r,r') p /\ ring_homomorphism(r,s) h /\
        ring_homomorphism(r',s') h' /\ ring_homomorphism(s,s') q /\
        (!a. a IN ring_carrier r ==> q(h a) = h'(p a)) /\
        module r M /\ module r' M' /\
        module_homomorphism r (M,restrict_scalars p M') f
        ==> ?t. module_homomorphism s
                 (base_change_module (r,s) h M,
                  restrict_scalars q (base_change_module (r',s') h' M')) t /\
                (!c x. c IN ring_carrier s /\ x IN group_carrier(FST M)
                       ==> t(pure_tensor r (algebra_module (r,s) h,M) c x) =
                           pure_tensor r' (algebra_module (r',s') h',M')
                                         (q c) (f x)) /\
                (!t'. group_homomorphism
                       (FST(base_change_module (r,s) h M),
                        FST(base_change_module (r',s') h' M')) t' /\
                      (!c x. c IN ring_carrier s /\ x IN group_carrier(FST M)
                             ==> t'(pure_tensor r
                                     (algebra_module (r,s) h,M) c x) =
                                 pure_tensor r'
                                  (algebra_module (r',s') h',M') (q c) (f x))
                      ==> !z. z IN group_carrier
                                     (FST(base_change_module (r,s) h M))
                              ==> t' z = t z)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `semilinear_base_change_map (r:A ring,s:C ring) (r':K ring,s':L ring)
      (h:A->C,h':K->L) (p:A->K,q:C->L)
      (M:B group#(A->B->B),M':D group#(K->D->D)) (f:B->D)` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `r':K ring`; `s':L ring`; `h:A->C`; `h':K->L`;
    `p:A->K`; `q:C->L`; `M:B group#(A->B->B)`; `M':D group#(K->D->D)`;
    `f:B->D`] SEMILINEAR_BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN
              ASSUME_TAC(REWRITE_RULE
               [restrict_scalars; FST; BASE_CHANGE_MODULE]
               (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th)))
   ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t':((C#B->A)->bool)->((L#D->K)->bool)` THEN
  REWRITE_TAC[BASE_CHANGE_MODULE] THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE THEN
  EXISTS_TAC
   `FST(tensor_module r' (algebra_module (r':K ring,s':L ring) h',
                          M':D group#(K->D->D)))` THEN
  ASM_SIMP_TAC[ETA_AX; MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE;
               RING_ADDITIVE_GROUP]);;

let SEMILINEAR_BASE_CHANGE_MAP_ID = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) z.
        z IN group_carrier(FST(base_change_module (r,s) h M))
        ==> semilinear_base_change_map (r,s) (r,s) (h,h)
              ((\a. a),(\c. c)) (M,M) (\x. x) z = z`,
  SIMP_TAC[semilinear_base_change_map; BASE_CHANGE_MODULE;
           SEMILINEAR_TENSOR_MAP_ID]);;

let SEMILINEAR_BASE_CHANGE_MAP_COMPOSE = prove
 (`!r s r' s' r'' s'' (h:A->C) (h':K->L) (h'':E->F) (p:A->K) (q:C->L)
    (p':K->E) (q':L->F) (M:B group#(A->B->B)) (M':D group#(K->D->D))
    (M'':G group#(E->G->G)) f f'.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r',s') h' /\
        ring_homomorphism(r'',s'') h'' /\
        ring_homomorphism(r,r') p /\ ring_homomorphism(s,s') q /\
        ring_homomorphism(r',r'') p' /\ ring_homomorphism(s',s'') q' /\
        (!a. a IN ring_carrier r ==> q(h a) = h'(p a)) /\
        (!a. a IN ring_carrier r' ==> q'(h' a) = h''(p' a)) /\
        module r M /\ module r' M' /\
        module_homomorphism r (M,restrict_scalars p M') f /\
        module_homomorphism r' (M',restrict_scalars p' M'') f'
        ==> !z. z IN group_carrier(FST(base_change_module (r,s) h M))
                ==> semilinear_base_change_map (r,s) (r'',s'') (h,h'')
                      (p' o p,q' o q) (M,M'') (f' o f) z =
                    semilinear_base_change_map (r',s') (r'',s'') (h',h'')
                      (p',q') (M',M'') f'
                     (semilinear_base_change_map (r,s) (r',s') (h,h')
                        (p,q) (M,M') f z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[semilinear_base_change_map; BASE_CHANGE_MODULE] THEN
  MATCH_MP_TAC SEMILINEAR_TENSOR_MAP_COMPOSE THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN CONJ_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_ALGEBRA_MODULE_SEMILINEAR THEN
  ASM_REWRITE_TAC[]);;

let BASE_CHANGE_MAP_SEMILINEAR = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) (M':D group#(A->D->D)) u.
        base_change_map (r,s) h (M,M') u =
        semilinear_base_change_map (r,s) (r,s) (h,h) ((\a. a),(\c. c))
                                   (M,M') u`,
  REWRITE_TAC[base_change_map; semilinear_base_change_map;
              TENSOR_MODULE_MAP_SEMILINEAR]);;

(* ------------------------------------------------------------------------- *)
(* Extension of scalars of free modules. s (x)_r free_module r k is          *)
(* isomorphic to free_module s k, by c (x) x |-> c times the coordinatewise  *)
(* image of x, with the inverse that sends each basis vector e_i to          *)
(* 1 (x) e_i (MODULE_ISOMORPHISMS_BASE_CHANGE_FREE_MODULE has the two maps   *)
(* together). So the extension of scalars of a finitely generated module is  *)
(* finitely generated. A basis b of M gives the basis {1 (x) x | x IN b} of  *)
(* s (x)_r M, with x |-> 1 (x) x injective on b when s is nontrivial; so the *)
(* extension of scalars of a finite free module is finite free, of the same  *)
(* dimension when s is nontrivial.                                           *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISMS_BASE_CHANGE_FREE_MODULE = prove
 (`!r s (h:A->C) (k:K->bool).
        ring_homomorphism(r,s) h
        ==> ?f g. module_isomorphisms s
                   (base_change_module (r,s) h (free_module r k),
                    free_module s k) (f,g) /\
                  (!c x. c IN ring_carrier s /\
                         x IN group_carrier(FST(free_module r k))
                         ==> f(pure_tensor r
                                (algebra_module (r,s) h,free_module r k) c x) =
                             SND(free_module s k) c (free_module_map k h x)) /\
                  (!i. i IN k
                       ==> g(free_module_basis s k i) =
                           pure_tensor r
                            (algebra_module (r,s) h,free_module r k)
                            (ring_1 s) (free_module_basis r k i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_MODULE_MAP_BASIS) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`;
                 `free_module (r:A ring) (k:K->bool)`]
    MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `k:K->bool`]
    MODULE_HOMOMORPHISM_FREE_MODULE_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`;
                 `free_module (r:A ring) (k:K->bool)`]
    MODULE_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN REPEAT DISCH_TAC THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(REWRITE_RULE[RESTRICT_SCALARS]
          (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th))
    with Failure _ -> ALL_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `free_module (r:A ring) (k:K->bool)`;
    `free_module (s:C ring) (k:K->bool)`;
    `free_module_map (k:K->bool) (h:A->C)`]
   BASE_CHANGE_LIFT_EXISTS) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:((C#(K->A)->A)->bool)->K->C`
   (CONJUNCTS_THEN2 (LABEL_TAC "f") ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`s:C ring`; `k:K->bool`;
    `base_change_module (r:A ring,s:C ring) h (free_module r (k:K->bool))`;
    `\i:K. pure_tensor r (algebra_module (r,s) (h:A->C),
                          free_module r (k:K->bool))
                         (ring_1 s) (free_module_basis r k i)`]
   (MODULE_VAR_RULE FREE_MODULE_UNIVERSAL)) THEN
  ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(K->C)->(C#(K->A)->A)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "g")
     (ASSUME_TAC o BETA_RULE o CONJUNCT1))) THEN
  MAP_EVERY EXISTS_TAC
   [`f:((C#(K->A)->A)->bool)->K->C`; `g:(K->C)->(C#(K->A)->A)->bool`] THEN
  ASM_REWRITE_TAC[module_isomorphisms] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_BASE_CHANGE_MODULE_GEN THEN
    EXISTS_TAC
     `base_change_module (r:A ring,s:C ring) h
        (free_module r (k:K->bool))` THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID; RING_1;
                 MODULE_1_SMUL_GEN] THEN
    CONJ_TAC THENL
     [USE_THEN "f" (fun fth -> USE_THEN "g" (fun gth -> ACCEPT_TAC
       (MATCH_MP MODULE_HOMOMORPHISM_COMPOSE_ALT (CONJ fth gth))));
      ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_FREE_MODULE THEN
    EXISTS_TAC
     `restrict_scalars (h:A->C)
       (base_change_module (r:A ring,s) h (free_module r (k:K->bool)))` THEN
    ASM_SIMP_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC
     `restrict_scalars (h:A->C) (free_module (s:C ring) (k:K->bool))` THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN THEN
    EXISTS_TAC `s:C ring` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_FREE_MODULE THEN
    EXISTS_TAC `free_module (s:C ring) (k:K->bool)` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; RING_1; MODULE_1_SMUL_GEN;
                 FREE_MODULE_BASIS_IN_FREE_MODULE; MODULE_FREE_MODULE] THEN
    USE_THEN "g" (fun gth -> USE_THEN "f" (fun fth -> ACCEPT_TAC
     (MATCH_MP MODULE_HOMOMORPHISM_COMPOSE_ALT (CONJ gth fth))))]);;

let BASE_CHANGE_FREE_MODULE_BASIS = prove
 (`!r s (h:A->C) (k:K->bool).
        ring_homomorphism(r,s) h
        ==> ?ps. module_isomorphism s
                  (free_module s k,
                   base_change_module (r,s) h (free_module r k)) ps /\
                 !i. i IN k
                     ==> ps(free_module_basis s k i) =
                         pure_tensor r
                          (algebra_module (r,s) h,free_module r k)
                          (ring_1 s) (free_module_basis r k i)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC `k:K->bool` o
    MATCH_MP MODULE_ISOMORPHISMS_BASE_CHANGE_FREE_MODULE) THEN
  MESON_TAC[MODULE_ISOMORPHISMS_IMP_ISOMORPHISM_ALT]);;

let ISOMORPHIC_BASE_CHANGE_FREE_MODULE = prove
 (`!r s (h:A->C) (k:K->bool).
        ring_homomorphism(r,s) h
        ==> isomorphic_module s
             (base_change_module (r,s) h (free_module r k),free_module s k)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_ISOMORPHIC THEN
  ASM_SMT_TAC[BASE_CHANGE_FREE_MODULE_BASIS]);;

let BASE_CHANGE_FREE_MODULE_MAP = prove
 (`!r s (h:A->C) (k:K->bool).
        ring_homomorphism(r,s) h
        ==> ?ps. module_isomorphism s
                  (base_change_module (r,s) h (free_module r k),
                   free_module s k) ps /\
                 !c x. c IN ring_carrier s /\
                       x IN group_carrier(FST(free_module r k))
                       ==> ps(pure_tensor r
                               (algebra_module (r,s) h,free_module r k) c x) =
                           SND(free_module s k) c (free_module_map k h x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC `k:K->bool` o
    MATCH_MP MODULE_ISOMORPHISMS_BASE_CHANGE_FREE_MODULE) THEN
  MESON_TAC[MODULE_ISOMORPHISMS_IMP_ISOMORPHISM]);;

let FINITELY_GENERATED_BASE_CHANGE_MODULE = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ module r M /\
        finitely_generated_module r M
        ==> finitely_generated_module s (base_change_module (r,s) h M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
    FINITELY_GENERATED_MODULE_EPIMORPHISM_FREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:B->bool`
    (X_CHOOSE_THEN `f:(B->A)->B` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC(ISPECL
   [`s:C ring`;
    `base_change_module (r:A ring,s:C ring) h (free_module r (k:B->bool))`;
    `base_change_module (r:A ring,s:C ring) h (M:B group#(A->B->B))`]
   FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE) THEN
  EXISTS_TAC
   `base_change_map (r:A ring,s:C ring) h
     (free_module r (k:B->bool),M:B group#(A->B->B)) f` THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_FREE_MODULE;
               MODULE_EPIMORPHISM_BASE_CHANGE_MAP] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
   [MATCH_MP ISOMORPHIC_MODULE_FINITE_GENERATION
     (ISPEC `k:B->bool`
       (MATCH_MP ISOMORPHIC_BASE_CHANGE_FREE_MODULE th))]) THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE]);;

let MODULE_BASIS_BASE_CHANGE_MODULE = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) b.
        ring_homomorphism(r,s) h /\ module r M /\ module_basis r M b
        ==> module_basis s (base_change_module (r,s) h M)
              (IMAGE (pure_tensor r (algebra_module (r,s) h,M) (ring_1 s))
                     b) /\
            (~trivial_ring s
             ==> !x y. x IN b /\ y IN b /\
                       pure_tensor r (algebra_module (r,s) h,M)
                                     (ring_1 s) x =
                       pure_tensor r (algebra_module (r,s) h,M)
                                     (ring_1 s) y
                       ==> x = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ph = \c:B->A. group_sum (FST M) b
                    (\x. SND (M:B group#(A->B->B)) (c x) x)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `b:B->bool`]
    BASE_CHANGE_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:(B->C)->((C#(B->A)->A)->bool)`
    STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `Ps = base_change_map (r,s) (h:A->C)
          (free_module r (b:B->bool),M:B group#(A->B->B)) ph o
         (ps:(B->C)->((C#(B->A)->A)->bool))` THEN
  SUBGOAL_THEN
   `module_isomorphism s
     (free_module s (b:B->bool),
      base_change_module (r,s) (h:A->C) (M:B group#(A->B->B)))
     (Ps:(B->C)->((C#B->A)->bool))`
  (LABEL_TAC "Ps") THENL
   [EXPAND_TAC "Ps" THEN MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `base_change_module (r,s) (h:A->C)
                 (free_module (r:A ring) (b:B->bool))` THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_BASE_CHANGE_MAP; MODULE_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN b
        ==> (Ps:(B->C)->((C#B->A)->bool)) (free_module_basis s b x) =
            pure_tensor r (algebra_module (r,s) (h:A->C),
                             M:B group#(A->B->B)) (ring_1 s) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN EXPAND_TAC "Ps" THEN
    ASM_SIMP_TAC[o_THM; MODULE_VAR_RULE BASE_CHANGE_MAP; MODULE_FREE_MODULE;
                 MODULE_ISOMORPHISM_IMP_HOMOMORPHISM; RING_1;
                 FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    AP_TERM_TAC THEN EXPAND_TAC "ph" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(MODULE_VAR_RULE GROUP_SUM_FREE_MODULE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM(MP_TAC o MATCH_MP
     (MODULE_VAR_RULE MODULE_BASIS_IMP_SUBSET)) THEN
    SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (pure_tensor r (algebra_module (r,s) (h:A->C),
                              M:B group#(A->B->B)) (ring_1 s)) b =
      IMAGE (Ps:(B->C)->((C#B->A)->bool))
            (IMAGE (free_module_basis s b) b)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
      MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC MODULE_BASIS_ISOMORPHIC_IMAGE_GEN THEN
      EXISTS_TAC `free_module (s:C ring) (b:B->bool)` THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_BASE_CHANGE_MODULE;
                   MODULE_BASIS_FREE_MODULE]];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`s:C ring`; `b:B->bool`] FREE_MODULE_BASIS_INJECTIVE)
    THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "Ps"
     (MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM) THEN
    REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]]);;

let FINITE_FREE_MODULE_BASE_CHANGE = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ module r M /\ finite_free_module r M
        ==> finite_free_module s (base_change_module (r,s) h M)`,
  REWRITE_TAC[finite_free_module] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `IMAGE (pure_tensor r (algebra_module (r,s) (h:A->C),
                            M:B group#(A->B->B)) (ring_1 s)) b` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `M:B group#(A->B->B)`;
                 `b:B->bool`] MODULE_BASIS_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

let MODULE_DIMENSION_BASE_CHANGE_MODULE = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ~trivial_ring s /\ ring_homomorphism(r,s) h /\ module r M /\
        finite_free_module r M
        ==> module_dimension s (base_change_module (r,s) h M) =
            module_dimension r M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_free_module; TRIVIAL_RING_10] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `~(ring_1 r:A = ring_0 r)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    ISOMORPHIC_MODULE_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    MODULE_DIMENSION_ISOMORPHIC_FREE_MODULE) THEN
  ASM_REWRITE_TAC[TRIVIAL_RING_10] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`s:C ring`; `base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))`;
    `b:B->bool`] MODULE_DIMENSION_ISOMORPHIC_FREE_MODULE) THEN
  ASM_SIMP_TAC[TRIVIAL_RING_10; MODULE_BASE_CHANGE_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `base_change_module (r,s) (h:A->C) (free_module r (b:B->bool))` THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
    ASM_SIMP_TAC[ISOMORPHIC_BASE_CHANGE_FREE_MODULE];
    MATCH_MP_TAC ISOMORPHIC_BASE_CHANGE_MODULES THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE]]);;

(* ------------------------------------------------------------------------- *)
(* Extension of scalars of quotients. s (x) (M/n) is isomorphic to           *)
(* (s (x) M)/image(s (x) n) as an s-module, by the right exactness of        *)
(* s (x) - and the first isomorphism theorem over s.                         *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHIC_BASE_CHANGE_QUOTIENT_MODULE = prove
 (`!r s (h:A->C) G (e:A->B->B) n.
        ring_homomorphism(r,s) h /\ module r (G,e) /\ submodule r (G,e) n
        ==> isomorphic_module s
             (base_change_module (r,s) h (quotient_module (G,e) n),
              quotient_module (base_change_module (r,s) h (G,e))
               (group_image
                 (FST(base_change_module (r,s) h (subgroup_generated G n,e)),
                  FST(base_change_module (r,s) h (G,e)))
                 (base_change_map (r,s) h ((subgroup_generated G n,e),(G,e))
                                  (\x. x))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    SHORT_EXACT_MODULE_SEQUENCE_SUBMODULE) THEN
  ASM_REWRITE_TAC[short_exact_module_sequence] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(subgroup_generated G (n:B->bool),(e:A->B->B))`;
    `(G:B group,e:A->B->B)`; `quotient_module (G:B group,e:A->B->B) n`;
    `algebra_module (r:A ring,s:C ring) (h:A->C)`;
    `\x:B. x`; `right_coset G (n:B->bool)`]
   TENSOR_MODULE_RIGHT_EXACT_RIGHT) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; MODULE_ALGEBRA_MODULE; module_exactness] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT1) THEN
  REWRITE_TAC[GSYM base_change_map; GSYM BASE_CHANGE_MODULE] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_EPIMORPHISM_QUOTIENT THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE] THEN
  MATCH_MP_TAC MODULE_EPIMORPHISM_BASE_CHANGE_MAP THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* Extension of scalars along r -> r/j. The extension of scalars of M is     *)
(* isomorphic to M/jM as a module over r/j (module_mod_ideal r M j of        *)
(* Algebra/modules.ml), by 1 (x) x |-> x + jM, and 1 (x) x is zero exactly   *)
(* for x in jM.                                                              *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_MODULE_QUOTIENT_RING = prove
 (`!r j (M:B group#(A->B->B)).
        ring_ideal r j /\ module r M
        ==> (!x. x IN group_carrier(FST M)
                 ==> (pure_tensor r
                       (algebra_module (r,quotient_ring r j) (ring_coset r j),
                        M)
                       (ring_1(quotient_ring r j)) x =
                      group_id(FST(base_change_module (r,quotient_ring r j)
                                                      (ring_coset r j) M)) <=>
                      x IN module_ideal_product r M j
                                                (group_carrier(FST M)))) /\
            (?f. module_isomorphism (quotient_ring r j)
                  (base_change_module (r,quotient_ring r j) (ring_coset r j) M,
                   module_mod_ideal r M j) f /\
                 !x. x IN group_carrier(FST M)
                     ==> f(pure_tensor r
                            (algebra_module (r,quotient_ring r j)
                                            (ring_coset r j),M)
                            (ring_1(quotient_ring r j)) x) =
                         right_coset (FST M)
                          (module_ideal_product r M j (group_carrier(FST M)))
                          x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `j:A->bool`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`]
    MODULE_MODULE_MOD_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (j:A->bool)`;
                 `ring_coset r (j:A->bool)`; `(G:B group,e:A->B->B)`]
    CARRIER_BASE_CHANGE_MODULE_RING_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (j:A->bool)`;
                 `ring_coset r (j:A->bool)`; `(G:B group,e:A->B->B)`;
                 `j:A->bool`; `group_carrier(G:B group)`]
    BASE_CHANGE_MODULE_IDEAL_PRODUCT) THEN
  ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; FST; SUBSET_REFL] THEN
  SUBGOAL_THEN
   `IMAGE (ring_coset r j) j = {ring_0(quotient_ring r (j:A->bool))}`
  SUBST1_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
      MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0] THEN MATCH_MP_TAC(SET_RULE
     `(?x. x IN s) /\ (!x. x IN s ==> (f:A->B) x = a)
      ==> IMAGE f s = {a}`) THEN
    ASM_SIMP_TAC[RING_COSET_EQ_IDEAL] THEN ASM_MESON_TAC[IN_RING_IDEAL_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_VAR_RULE MODULE_IDEAL_PRODUCT_ZERO; SUBSET_REFL;
               MODULE_BASE_CHANGE_MODULE] THEN
  ABBREV_TAC
   `n = module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)` THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP (SET_RULE
   `{a} = IMAGE (f:A->B) s ==> !x. x IN s ==> f x = a`)) THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G /\ n subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_NORMAL_SUBGROUP; SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FST(module_mod_ideal r (G,(e:A->B->B)) j) = quotient_group G n /\
    !x. x IN group_carrier G
        ==> right_coset G n x IN group_carrier(quotient_group G n)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[module_mod_ideal; FST] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_ring r (j:A->bool)`; `ring_coset r (j:A->bool)`;
    `(G:B group,e:A->B->B)`; `module_mod_ideal r (G:B group,e:A->B->B) j`;
    `right_coset G (n:B->bool)`] BASE_CHANGE_LIFT_EXISTS) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS; FST; SND] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET] THEN EXPAND_TAC "n" THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MODULE_MOD_IDEAL_ACTION THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `kp:(((A->bool)#B->A)->bool)->B->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "kp") ASSUME_TAC))] THEN
  USE_THEN "kp" (MP_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  ASM_SIMP_TAC[group_homomorphism; QUOTIENT_GROUP_ID] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> kp(pure_tensor r
                (algebra_module (r,quotient_ring r j) (ring_coset r j),
                 (G,(e:A->B->B)))
                (ring_1(quotient_ring r j)) x) =
            right_coset G (n:B->bool) x`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_1; MODULE_1_SMUL_GEN]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[RIGHT_COSET_EQ_SUBGROUP]; ALL_TAC] THEN
  EXISTS_TAC `kp:(((A->bool)#B->A)->bool)->B->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_KERNEL_IMAGE THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; QUOTIENT_GROUP_ID;
               QUOTIENT_GROUP] THEN
  REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE; EXISTS_IN_IMAGE;
              FORALL_IN_GSPEC] THEN
  ASM_MESON_TAC[RIGHT_COSET_EQ_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* Cancellation. For an s-module P and an r-module N, P (x)_s (s (x)_r N) is *)
(* isomorphic to P (x)_r N as an s-module, by                                *)
(* p (x) (c (x) n) |-> (c p) (x) n, with the inverse                         *)
(* p (x) n |-> p (x) (1 (x) n). The two sides have the same universal        *)
(* property: an r-bilinear map b from P and N into an s-module Q with        *)
(* b (c p) n = c (b p n) gives an s-linear map on P (x)_r N                  *)
(* (LEFT_TENSOR_MODULE_LIFT), and an s-bilinear map on P and s (x)_r N that  *)
(* takes p and c (x) n to c (b p n) (MODULE_BILINEAR_BASE_CHANGE_LIFT). The  *)
(* two maps are obtained in this way, and their composites are the identity  *)
(* on the generators.                                                        *)
(* ------------------------------------------------------------------------- *)

let MODULE_BILINEAR_BASE_CHANGE_LIFT = prove
 (`!r s (h:A->B) (P:D group#(B->D->D)) (N:C group#(A->C->C))
     (Q:E group#(B->E->E)) b.
        ring_homomorphism(r,s) h /\ module s P /\ module r N /\ module s Q /\
        module_bilinear r (restrict_scalars h P,N,restrict_scalars h Q) b /\
        (!c p n. c IN ring_carrier s /\ p IN group_carrier(FST P) /\
                 n IN group_carrier(FST N)
                 ==> b (SND P c p) n = SND Q c (b p n))
        ==> ?t. module_bilinear s (P,base_change_module (r,s) h N,Q) t /\
                !p c n. p IN group_carrier(FST P) /\ c IN ring_carrier s /\
                        n IN group_carrier(FST N)
                        ==> t p (pure_tensor r (algebra_module (r,s) h,N)
                                               c n) =
                            SND Q c (b p n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_bilinear]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_BILINEAR_GEN]) THEN
  REWRITE_TAC[RESTRICT_SCALARS] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p. p IN group_carrier(FST(P:D group#(B->D->D)))
        ==> ?t. module_homomorphism s
                 (base_change_module (r,s) (h:A->B) (N:C group#(A->C->C)),
                  Q:E group#(B->E->E)) t /\
                !c n. c IN ring_carrier s /\ n IN group_carrier(FST N)
                      ==> t(pure_tensor r (algebra_module (r,s) h,N) c n) =
                          SND Q c ((b:D->C->E) p n)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BASE_CHANGE_LIFT_EXISTS THEN
    ASM_SIMP_TAC[ETA_AX];
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM]] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `t:D->((B#C->A)->bool)->E` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[module_bilinear; ETA_AX] THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier(FST(P:D group#(B->D->D))) /\
           y IN group_carrier(FST P)
           ==> !q. q IN group_carrier(FST(base_change_module (r,s) (h:A->B)
                                           (N:C group#(A->C->C))))
                   ==> (t:D->((B#C->A)->bool)->E)
                        (group_mul (FST P) x y) q =
                       group_mul (FST(Q:E group#(B->E->E))) (t x q) (t y q)) /\
    (!a x. a IN ring_carrier s /\ x IN group_carrier(FST P)
           ==> !q. q IN group_carrier(FST(base_change_module (r,s) (h:A->B)
                                           (N:C group#(A->C->C))))
                   ==> (t:D->((B#C->A)->bool)->E)
                        (SND (P:D group#(B->D->D)) a x) q =
                       SND (Q:E group#(B->E->E)) a (t x q))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_BASE_CHANGE_MODULE_GEN THEN
    EXISTS_TAC `Q:E group#(B->E->E)` THEN
    ASM_SIMP_TAC[GROUP_MUL; MODULE_SMUL_GEN; RING_1; MODULE_1_SMUL_GEN;
                 MODULE_HOMOMORPHISM_GROUP_MUL_GEN; ETA_AX] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `Q:E group#(B->E->E)` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN; ETA_AX];
    X_GEN_TAC `q:(B#C->A)->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]]);;

let TENSOR_MODULE_BASE_CHANGE_CANCEL = prove
 (`!r s (h:A->B) (P:D group#(B->D->D)) (N:C group#(A->C->C)).
        ring_homomorphism(r,s) h /\ module s P /\ module r N
        ==> ?f g. module_isomorphism s
                   (tensor_module s (P,base_change_module (r,s) h N),
                    left_tensor_module (r,s) h (P,N)) f /\
                  module_isomorphism s
                   (left_tensor_module (r,s) h (P,N),
                    tensor_module s (P,base_change_module (r,s) h N)) g /\
                  (!z. z IN group_carrier
                             (FST(tensor_module s
                                   (P,base_change_module (r,s) h N)))
                       ==> g(f z) = z) /\
                  (!w. w IN group_carrier
                             (FST(tensor_module r
                                   (restrict_scalars h P,N)))
                       ==> f(g w) = w) /\
                  (!p c n. p IN group_carrier(FST P) /\
                           c IN ring_carrier s /\
                           n IN group_carrier(FST N)
                           ==> f(pure_tensor s
                                  (P,base_change_module (r,s) h N) p
                                  (pure_tensor r
                                    (algebra_module (r,s) h,N) c n)) =
                               pure_tensor r (restrict_scalars h P,N)
                                             (SND P c p) n) /\
                  (!p n. p IN group_carrier(FST P) /\
                         n IN group_carrier(FST N)
                         ==> g(pure_tensor r
                                (restrict_scalars h P,N) p n) =
                             pure_tensor s
                              (P,base_change_module (r,s) h N) p
                              (pure_tensor r (algebra_module (r,s) h,N)
                                             (ring_1 s) n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module r (restrict_scalars (h:A->B) (P:D group#(B->D->D))) /\
    module s (base_change_module (r,s) h (N:C group#(A->C->C))) /\
    module s (left_tensor_module (r,s) h (P,N)) /\
    (!a. a IN ring_carrier r ==> h a IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_RESTRICT_SCALARS_GEN; MODULE_BASE_CHANGE_MODULE;
                  MODULE_LEFT_TENSOR_MODULE; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `h:A->B`; `P:D group#(B->D->D)`;
    `N:C group#(A->C->C)`;
    `left_tensor_module (r,s) (h:A->B)
      (P:D group#(B->D->D),N:C group#(A->C->C))`;
    `pure_tensor r (restrict_scalars (h:A->B) (P:D group#(B->D->D)),
                    N:C group#(A->C->C))`]
   MODULE_BILINEAR_BASE_CHANGE_LIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[module_bilinear; MODULE_HOMOMORPHISM_PURE_TENSOR;
                 MODULE_HOMOMORPHISM_INTO_RESTRICT_LEFT_TENSOR_MODULE;
                 LEFT_TENSOR_MODULE_ACTION];
    DISCH_THEN(X_CHOOSE_THEN `u:D->((B#C->A)->bool)->(D#C->A)->bool`
      STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `P:D group#(B->D->D)`;
    `base_change_module (r,s) (h:A->B) (N:C group#(A->C->C))`;
    `left_tensor_module (r,s) (h:A->B)
      (P:D group#(B->D->D),N:C group#(A->C->C))`;
    `u:D->((B#C->A)->bool)->(D#C->A)->bool`] TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f = tensor_lift s
         (P:D group#(B->D->D),
          base_change_module (r,s) (h:A->B) (N:C group#(A->C->C)))
         (left_tensor_module (r,s) h (P,N))
         (u:D->((B#C->A)->bool)->(D#C->A)->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f") ASSUME_TAC) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_bilinear]) THEN
  MP_TAC(ISPECL
   [`s:B ring`; `P:D group#(B->D->D)`;
    `base_change_module (r,s) (h:A->B) (N:C group#(A->C->C))`]
   PURE_TENSOR_BILINEAR_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `N:C group#(A->C->C)`]
    MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS;
                  GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `h:A->B`; `P:D group#(B->D->D)`;
    `N:C group#(A->C->C)`;
    `tensor_module s
      (P:D group#(B->D->D),
       base_change_module (r,s) (h:A->B) (N:C group#(A->C->C)))`;
    `\p n. pure_tensor s
            (P:D group#(B->D->D),
             base_change_module (r,s) (h:A->B) (N:C group#(A->C->C))) p
            (pure_tensor r (algebra_module (r,s) h,N) (ring_1 s) n)`]
   LEFT_TENSOR_MODULE_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_TENSOR_MODULE; MODULE_BILINEAR_GEN;
                    RESTRICT_SCALARS] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `g = tensor_lift r
         (restrict_scalars (h:A->B) (P:D group#(B->D->D)),
          N:C group#(A->C->C))
         (restrict_scalars h
           (tensor_module s (P,base_change_module (r,s) h N)))
         (\p n. pure_tensor s (P,base_change_module (r,s) h N) p
                 (pure_tensor r (algebra_module (r,s) h,N) (ring_1 s) n))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g") (ASSUME_TAC o BETA_RULE)) THEN
  USE_THEN "f" (fun fth -> USE_THEN "g" (fun gth ->
    ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_COMPOSE_ALT (CONJ fth gth)) THEN
    ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_COMPOSE_ALT (CONJ gth fth)))) THEN
  SUBGOAL_THEN
   `(!z. z IN group_carrier(FST(tensor_module s
           (P:D group#(B->D->D),
            base_change_module (r,s) (h:A->B) (N:C group#(A->C->C)))))
         ==> (g:((D#C->A)->bool)->(D#((B#C->A)->bool)->B)->bool)
              ((f:((D#((B#C->A)->bool)->B)->bool)->(D#C->A)->bool) z) = z) /\
    (!w. w IN group_carrier(FST(tensor_module r
           (restrict_scalars (h:A->B) (P:D group#(B->D->D)),
            N:C group#(A->C->C))))
         ==> (f:((D#((B#C->A)->bool)->B)->bool)->(D#C->A)->bool)
              ((g:((D#C->A)->bool)->(D#((B#C->A)->bool)->B)->bool) w) = w)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE_GEN THENL
     [EXISTS_TAC
       `tensor_module s
         (P:D group#(B->D->D),
          base_change_module (r,s) (h:A->B) (N:C group#(A->C->C)))` THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN
      X_GEN_TAC `p:D` THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      DISCH_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_BASE_CHANGE_MODULE_GEN THEN
      EXISTS_TAC
       `tensor_module s
         (P:D group#(B->D->D),
          base_change_module (r,s) (h:A->B) (N:C group#(A->C->C)))` THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PURE_TENSOR; ETA_AX; RING_1;
                   LEFT_TENSOR_MODULE_ACTION; MODULE_1_SMUL_GEN] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `left_tensor_module (r,s) (h:A->B)
         (P:D group#(B->D->D),N:C group#(A->C->C))` THEN
      ASM_SIMP_TAC[ETA_AX];
      EXISTS_TAC
       `restrict_scalars (h:A->B)
         (left_tensor_module (r,s) h
           (P:D group#(B->D->D),N:C group#(A->C->C)))` THEN
      ASM_SIMP_TAC[RESTRICT_SCALARS; RING_1; LEFT_TENSOR_MODULE_ACTION;
                   MODULE_1_SMUL_GEN] THEN
      CONJ_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_LEFT_TENSOR_MODULE THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`f:((D#((B#C->A)->bool)->B)->bool)->(D#C->A)->bool`;
    `g:((D#C->A)->bool)->(D#((B#C->A)->bool)->B)->bool`] THEN
  MP_TAC(ISPECL
   [`s:B ring`;
    `tensor_module s
      (P:D group#(B->D->D),
       base_change_module (r,s) (h:A->B) (N:C group#(A->C->C)))`;
    `left_tensor_module (r,s) (h:A->B)
      (P:D group#(B->D->D),N:C group#(A->C->C))`;
    `f:((D#((B#C->A)->bool)->B)->bool)->(D#C->A)->bool`;
    `g:((D#C->A)->bool)->(D#((B#C->A)->bool)->B)->bool`]
   MODULE_ISOMORPHISMS_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[module_isomorphisms; LEFT_TENSOR_MODULE] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[BASE_CHANGE_MODULE; PURE_TENSOR_IN_CARRIER;
               LEFT_TENSOR_MODULE_ACTION]);;

(* ------------------------------------------------------------------------- *)
(* The ring, tensor products and transitivity. The extension of scalars of   *)
(* the ring r is the ring s, by c (x) a |-> c h(a). Extension of scalars     *)
(* commutes with tensor products: s (x)_r (M (x)_r N) is isomorphic to       *)
(* (s (x)_r M) (x)_s (s (x)_r N), by                                         *)
(* c (x) (m (x) n) |-> (c (x) m) (x) (1 (x) n). And it is transitive: for a  *)
(* ring homomorphism k from s to u, u (x)_s (s (x)_r M) is isomorphic to     *)
(* u (x)_r M, the extension of scalars along k o h, by                       *)
(* c (x) (d (x) m) |-> (c k(d)) (x) m.                                       *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_RING_MODULE = prove
 (`!(r:A ring) (s:C ring) h.
        ring_homomorphism(r,s) h
        ==> ?t. module_isomorphism s
                 (base_change_module (r,s) h (ring_module r),
                  ring_module s) t /\
                !c a. c IN ring_carrier s /\ a IN ring_carrier r
                      ==> t(pure_tensor r
                              (algebra_module (r,s) h,ring_module r) c a) =
                          ring_mul s c (h a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->C)(ring_1 r) = ring_1 s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_1]; ALL_TAC] THEN
  ABBREV_TAC
   `t = tensor_lift r (algebra_module (r,s) (h:A->C),ring_module r)
                    (ring_additive_group s,\a. ring_mul s (h a))
                    (\c x. ring_mul s c (h x))` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `ring_additive_group r:A group`;
    `ring_mul r:A->A->A`; `ring_additive_group s:C group`;
    `ring_mul s:C->C->C`; `h:A->C`] BASE_CHANGE_LIFT) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ANTS_TAC THENL
   [REWRITE_TAC[ring_module; module_homomorphism; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
    STRIP_TAC] THEN
  EXISTS_TAC `t:((C#A->A)->bool)->C` THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`s:C ring`; `base_change_module (r,s) (h:A->C) (ring_module r)`;
    `ring_module(s:C ring)`; `t:((C#A->A)->bool)->C`;
    `\c. pure_tensor r (algebra_module (r,s) (h:A->C),ring_module r)
                       c (ring_1 r)`]
   MODULE_ISOMORPHISM_FROM_INVERSE) THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_RING_MODULE] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[BASE_CHANGE_MODULE; RING_MODULE; RING_ADDITIVE_GROUP] THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                 `ring_module(r:A ring)`] PURE_TENSOR_BILINEAR_GEN) THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_MODULE; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "TIN") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "TL")
     (LABEL_TAC "TR"))))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:C` THEN DISCH_TAC THEN
    USE_THEN "TIN" (fun th -> ASM_SIMP_TAC[th; RING_1]) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r,s) (h:A->C)`; `ring_module(r:A ring)`;
    `FST(tensor_module r (algebra_module (r,s) (h:A->C),ring_module r))`;
    `(\c. pure_tensor r (algebra_module (r,s) (h:A->C),ring_module r)
                        c (ring_1 r)) o (t:((C#A->A)->bool)->C)`;
    `\z:(C#A->A)->bool. z`]
   GROUP_HOMOMORPHISMS_EQ_FROM_TENSOR_MODULE) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_RING_MODULE;
               GROUP_HOMOMORPHISM_ID] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[o_THM]] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ring_additive_group(s:C ring)` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      REWRITE_TAC[BASE_CHANGE_MODULE; ring_module];
      MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                     `ring_module(r:A ring)`]
                    MODULE_HOMOMORPHISM_PURE_TENSOR) THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 r:A` o CONJUNCT1) THEN
      REWRITE_TAC[RING_MODULE; RING_ADDITIVE_GROUP; RING_1] THEN
      DISCH_THEN(MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      REWRITE_TAC[algebra_module]];
    ALL_TAC] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_MODULE; RING_ADDITIVE_GROUP] THEN
  MAP_EVERY X_GEN_TAC [`c:C`; `a:A`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[o_THM] THEN
  TRANS_TAC EQ_TRANS
   `pure_tensor r (algebra_module (r,s) (h:A->C),ring_module r) c
                    (ring_mul r a (ring_1 r))` THEN
  CONJ_TAC THENL [ALL_TAC; AP_TERM_TAC THEN ASM_SIMP_TAC[RING_MUL_RID]] THEN
  SUBGOAL_THEN `ring_mul s c ((h:A->C) a) = ring_mul s (h a) c`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  USE_THEN "TL" (fun th -> ASM_SIMP_TAC[th; RING_1]));;

let BASE_CHANGE_TENSOR_MODULE = prove
 (`!(r:A ring) (s:C ring) h (M:B group#(A->B->B)) (N:D group#(A->D->D)).
        ring_homomorphism(r,s) h /\ module r M /\ module r N
        ==> ?t. module_isomorphism s
                 (base_change_module (r,s) h (tensor_module r (M,N)),
                  tensor_module s (base_change_module (r,s) h M,
                                   base_change_module (r,s) h N)) t /\
                !c m n. c IN ring_carrier s /\ m IN group_carrier(FST M) /\
                        n IN group_carrier(FST N)
                        ==> t(pure_tensor r
                               (algebra_module (r,s) h,tensor_module r (M,N)) c
                               (pure_tensor r (M,N) m n)) =
                            pure_tensor s
                             (base_change_module (r,s) h M,
                              base_change_module (r,s) h N)
                             (pure_tensor r (algebra_module (r,s) h,M) c m)
                             (pure_tensor r (algebra_module (r,s) h,N)
                               (ring_1 s) n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module s (base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))) /\
    module s (base_change_module (r,s) (h:A->C) (N:D group#(A->D->D))) /\
    module r (algebra_module (r,s) (h:A->C)) /\
    (!a. a IN ring_carrier r ==> h a IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_ALGEBRA_MODULE;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:D group#(A->D->D)`;
    `restrict_scalars (h:A->C)
      (tensor_module s (base_change_module (r,s) h (M:B group#(A->B->B)),
                        base_change_module (r,s) h (N:D group#(A->D->D))))`;
    `\m n. pure_tensor s
            (base_change_module (r,s) (h:A->C) (M:B group#(A->B->B)),
             base_change_module (r,s) h (N:D group#(A->D->D)))
            (pure_tensor r (algebra_module (r,s) h,M) (ring_1 s) m)
            (pure_tensor r (algebra_module (r,s) h,N) (ring_1 s) n)`]
   (MODULE_VAR_RULE TENSOR_MODULE_UNIVERSAL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN EXISTS_TAC `s:C ring` THEN
      ASM_REWRITE_TAC[MODULE_TENSOR_MODULE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`s:C ring`; `base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))`;
      `base_change_module (r,s) (h:A->C) (N:D group#(A->D->D))`]
     PURE_TENSOR_BILINEAR_GEN) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `N:D group#(A->D->D)`]
      MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `M:B group#(A->B->B)`]
      MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS;
                    GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[MODULE_BILINEAR_GEN; RESTRICT_SCALARS] THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN
     `f0:((B#D->A)->bool)->(((C#B->A)->bool)#((C#D->A)->bool)->C)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o BETA_RULE o CONJUNCT1)))] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`;
    `tensor_module r (M:B group#(A->B->B),N:D group#(A->D->D))`;
    `tensor_module s (base_change_module (r,s) (h:A->C) (M:B group#(A->B->B)),
                      base_change_module (r,s) h (N:D group#(A->D->D)))`;
    `f0:((B#D->A)->bool)->(((C#B->A)->bool)#((C#D->A)->bool)->C)->bool`]
   BASE_CHANGE_LIFT_EXISTS) THEN
  ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `t:((C#((B#D->A)->bool)->A)->bool)->
      (((C#B->A)->bool)#((C#D->A)->bool)->C)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "t") ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`s:C ring`; `base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))`;
    `base_change_module (r,s) (h:A->C) (N:D group#(A->D->D))`]
   PURE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o GSYM o el 3 o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (algebra_module (r,s) (h:A->C),M:B group#(A->B->B))`;
    `restrict_scalars (h:A->C)
      (base_change_module (r,s) h (M:B group#(A->B->B)))`;
    `N:D group#(A->D->D)`; `N:D group#(A->D->D)`]
   TENSOR_MODULE_SOURCE_EQ) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RESTRICT_SCALARS; BASE_CHANGE_MODULE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BASE_CHANGE_MODULE_RESTRICT THEN
    ASM_REWRITE_TAC[BASE_CHANGE_MODULE];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`;
    `base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))`;
    `N:D group#(A->D->D)`] TENSOR_MODULE_BASE_CHANGE_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `fc:((((C#B->A)->bool)#((C#D->A)->bool)->C)->bool)->
       (((C#B->A)->bool)#D->A)->bool`
   (X_CHOOSE_THEN
    `gc:((((C#B->A)->bool)#D->A)->bool)->
        (((C#B->A)->bool)#((C#D->A)->bool)->C)->bool`
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "gc")
      (ASSUME_TAC o last o CONJUNCTS))))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r,s) (h:A->C)`; `M:B group#(A->B->B)`;
    `N:D group#(A->D->D)`] MODULE_ISOMORPHISM_TENSOR_ASSOC) THEN
  ASM_REWRITE_TAC[ALGEBRA_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `h0:((((C#B->A)->bool)#D->A)->bool)->(C#((B#D->A)->bool)->A)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "h0") ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (tensor_module r (tensor_module r (algebra_module (r,s) (h:A->C),
                                        M:B group#(A->B->B)),
                       N:D group#(A->D->D)),
      restrict_scalars h
       (tensor_module s (base_change_module (r,s) h M,
                         base_change_module (r,s) h N)))
     (gc:((((C#B->A)->bool)#D->A)->bool)->
         (((C#B->A)->bool)#((C#D->A)->bool)->C)->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `s:C ring`; `h:A->C`;
      `base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))`;
      `N:D group#(A->D->D)`;
      `tensor_module s (base_change_module (r,s) (h:A->C)
                         (M:B group#(A->B->B)),
                        base_change_module (r,s) h (N:D group#(A->D->D)))`;
      `gc:((((C#B->A)->bool)#D->A)->bool)->
          (((C#B->A)->bool)#((C#D->A)->bool)->C)->bool`]
     MODULE_HOMOMORPHISM_FROM_LEFT_TENSOR_MODULE) THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  EXISTS_TAC
   `t:((C#((B#D->A)->bool)->A)->bool)->
      (((C#B->A)->bool)#((C#D->A)->bool)->C)->bool` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[PURE_TENSOR_IN_CARRIER; BASE_CHANGE_MODULE; RING_1;
                 BASE_CHANGE_MODULE_ACTION_GEN; RING_MUL_RID]] THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM; MODULE_TENSOR_MODULE;
               MODULE_BASE_CHANGE_MODULE] THEN
  REWRITE_TAC[BASE_CHANGE_MODULE] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (algebra_module (r,s) (h:A->C),
                      tensor_module r (M:B group#(A->B->B),
                                       N:D group#(A->D->D)))`;
    `restrict_scalars (h:A->C)
      (tensor_module s (base_change_module (r,s) h (M:B group#(A->B->B)),
                        base_change_module (r,s) h (N:D group#(A->D->D))))`;
    `tensor_module r (tensor_module r (algebra_module (r,s) (h:A->C),
                                       M:B group#(A->B->B)),
                      N:D group#(A->D->D))`;
    `t:((C#((B#D->A)->bool)->A)->bool)->
       (((C#B->A)->bool)#((C#D->A)->bool)->C)->bool`;
    `h0:((((C#B->A)->bool)#D->A)->bool)->(C#((B#D->A)->bool)->A)->bool`;
    `gc:((((C#B->A)->bool)#D->A)->bool)->
        (((C#B->A)->bool)#((C#D->A)->bool)->C)->bool`]
   MODULE_ISOMORPHISM_CANCEL_RIGHT) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM) THEN
    REWRITE_TAC[RESTRICT_SCALARS]] THEN
  ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM; MODULE_TENSOR_MODULE;
                 RESTRICT_SCALARS] THEN
    USE_THEN "gc" (MP_TAC o
      MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[LEFT_TENSOR_MODULE];
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_TENSOR_TENSOR_MODULE THEN
    EXISTS_TAC
     `restrict_scalars (h:A->C)
       (tensor_module s
         (base_change_module (r,s) h (M:B group#(A->B->B)),
          base_change_module (r,s) h (N:D group#(A->D->D))))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `tensor_module r (algebra_module (r,s) (h:A->C),
                         tensor_module r (M:B group#(A->B->B),
                                          N:D group#(A->D->D)))` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
      MATCH_MP_TAC(REWRITE_RULE[GSYM restrict_scalars]
       (MODULE_VAR_RULE MODULE_HOMOMORPHISM_BASE_CHANGE_RESTRICT)) THEN
      ASM_REWRITE_TAC[MODULE_TENSOR_MODULE];
      ASM_SIMP_TAC[PURE_TENSOR_IN_CARRIER; BASE_CHANGE_MODULE; ALGEBRA_MODULE;
                   RING_1; BASE_CHANGE_MODULE_ACTION_GEN; RING_MUL_RID]]]);;

let BASE_CHANGE_TRANSITIVE = prove
 (`!(r:A ring) (s:C ring) (u:E ring) h k (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ ring_homomorphism(s,u) k /\ module r M
        ==> ?t. module_isomorphism u
                 (base_change_module (s,u) k (base_change_module (r,s) h M),
                  base_change_module (r,u) (k o h) M) t /\
                !c d m. c IN ring_carrier u /\ d IN ring_carrier s /\
                        m IN group_carrier(FST M)
                        ==> t(pure_tensor s
                               (algebra_module (s,u) k,
                                base_change_module (r,s) h M) c
                               (pure_tensor r (algebra_module (r,s) h,M)
                                 d m)) =
                            pure_tensor r (algebra_module (r,u) (k o h),M)
                             (ring_mul u c (k d)) m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,u) ((k:C->E) o (h:A->C)) /\ k(ring_1 s) = ring_1 u`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `u:E ring`; `(k:C->E) o (h:A->C)`;
                 `M:B group#(A->B->B)`]
    MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  MP_TAC(ISPECL [`s:C ring`; `u:E ring`; `k:C->E`;
                 `base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))`]
    MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `M:B group#(A->B->B)`]
    MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `M:B group#(A->B->B)`;
    `restrict_scalars (k:C->E)
      (base_change_module (r,u) (k o (h:A->C)) (M:B group#(A->B->B)))`;
    `pure_tensor r (algebra_module (r,u) ((k:C->E) o (h:A->C)),
                    M:B group#(A->B->B)) (ring_1 u)`]
   BASE_CHANGE_LIFT_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RESTRICT_SCALARS_COMPOSE] THEN
    ASM_MESON_TAC[MODULE_RESTRICT_SCALARS_GEN; MODULE_BASE_CHANGE_MODULE];
    REWRITE_TAC[RESTRICT_SCALARS]] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:((C#B->A)->bool)->(E#B->A)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`s:C ring`; `u:E ring`; `k:C->E`;
    `base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))`;
    `base_change_module (r,u) ((k:C->E) o (h:A->C)) (M:B group#(A->B->B))`;
    `t1:((C#B->A)->bool)->(E#B->A)->bool`] BASE_CHANGE_LIFT_EXISTS) THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `t:((E#((C#B->A)->bool)->C)->bool)->(E#B->A)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "t") ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `u:E ring`; `(k:C->E) o (h:A->C)`; `M:B group#(A->B->B)`;
    `base_change_module (s,u) (k:C->E)
      (base_change_module (r,s) (h:A->C) (M:B group#(A->B->B)))`;
    `pure_tensor s (algebra_module (s,u) (k:C->E),
                    base_change_module (r,s) (h:A->C) (M:B group#(A->B->B)))
                   (ring_1 u) o
     pure_tensor r (algebra_module (r,s) (h:A->C),M:B group#(A->B->B))
                   (ring_1 s)`]
   BASE_CHANGE_LIFT_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS_COMPOSE THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[o_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `t':((E#B->A)->bool)->(E#((C#B->A)->bool)->C)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "t'") ASSUME_TAC)) THEN
  USE_THEN "t" (fun th -> USE_THEN "t'" (fun th' ->
    ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_COMPOSE_ALT (CONJ th th')) THEN
    ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_COMPOSE_ALT (CONJ th' th)))) THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(REWRITE_RULE[RESTRICT_SCALARS]
          (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th))
    with Failure _ -> ALL_TAC) THEN
  EXISTS_TAC `t:((E#((C#B->A)->bool)->C)->bool)->(E#B->A)->bool` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISMS_IMP_ISOMORPHISM THEN
    EXISTS_TAC `t':((E#B->A)->bool)->(E#((C#B->A)->bool)->C)->bool` THEN
    ASM_REWRITE_TAC[module_isomorphisms] THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_BASE_CHANGE_MODULE_GEN THENL
     [EXISTS_TAC
       `base_change_module (s,u) (k:C->E)
         (base_change_module (r,s) (h:A->C) (M:B group#(A->B->B)))` THEN
      ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_HOMOMORPHISM_ID;
                   RING_1; MODULE_1_SMUL_GEN] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISMS_EQ_FROM_BASE_CHANGE_MODULE_GEN THEN
      EXISTS_TAC
       `restrict_scalars (k:C->E) (base_change_module (s,u) k
          (base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))))` THEN
      ASM_SIMP_TAC[ETA_AX; RING_1; MODULE_1_SMUL_GEN;
                   MODULE_BASE_CHANGE_MODULE] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `restrict_scalars (k:C->E)
         (base_change_module (r,u) (k o (h:A->C)) (M:B group#(A->B->B)))` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN THEN
      EXISTS_TAC `u:E ring` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC
       `base_change_module (r,u) ((k:C->E) o (h:A->C))
         (M:B group#(A->B->B))` THEN
      ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_HOMOMORPHISM_ID;
                   RING_1; MODULE_1_SMUL_GEN]];
    MAP_EVERY X_GEN_TAC [`c:E`; `d:C`; `m:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(k:C->E) d IN ring_carrier u` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[BASE_CHANGE_MODULE; PURE_TENSOR_IN_CARRIER;
                 BASE_CHANGE_MODULE_ACTION_GEN; RING_1; RING_MUL_RID]]);;

let ISOMORPHIC_BASE_CHANGE_MODULE_COMPOSE = prove
 (`!r s t (h:A->C) (k:C->E) (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ ring_homomorphism(s,t) k /\ module r M
        ==> isomorphic_module t
             (base_change_module (r,t) (k o h) M,
              base_change_module (s,t) k (base_change_module (r,s) h M))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
  REWRITE_TAC[isomorphic_module] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `t:E ring`; `h:A->C`; `k:C->E`;
                 `M:B group#(A->B->B)`] BASE_CHANGE_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
