(* ========================================================================= *)
(* The real vector spaces real^N and the real matrices real^N^M as instances *)
(* of the modules over a ring and of the matrices over a ring.               *)
(*                                                                           *)
(* The file joins the vectors and matrices of Multivariate/vectors.ml and    *)
(* Multivariate/determinants.ml to the modules of Algebra/modules.ml and     *)
(* Algebra/vectorspaces.ml and to the matrices over a ring of                *)
(* Algebra/matrix_groups.ml and Algebra/matrix_modules.ml, at real_ring, so  *)
(* that what is proved for all rings or all fields (quotients, sums, tensor  *)
(* products and duals of modules, the linear groups as groups) can be used   *)
(* for real^N. It stands in Multivariate/ because it needs both sides, and   *)
(* the files of Algebra/ do not depend on Multivariate/.                     *)
(*                                                                           *)
(* The vectors real^N are the module V = ring_vector_module real_ring, the   *)
(* pair of the additive group of real^N and (%), and the notions of modules  *)
(* at V are those of Multivariate/vectors.ml:                                *)
(*                                                                           *)
(*   submodule real_ring V                 =  subspace                       *)
(*   module_span real_ring V               =  span                           *)
(*   module_independent real_ring V        =  independent                    *)
(*   module_dim real_ring V                =  dim                            *)
(*   module_matroid real_ring V            =  euclidean_matroid              *)
(*   module_homomorphism real_ring (V,V)   =  linear                         *)
(*   module_bilinear real_ring (V,V,V)     =  bilinear                       *)
(*                                                                           *)
(* The matrices real^N^M are the matrices over real_ring, with the same      *)
(* operations (ring_matrix_mul real_ring = matrix_mul, ring_matrix_det       *)
(* real_ring = det, and so on), and general_linear_group real_ring consists  *)
(* of the invertible matrices. Where a right-hand side is a constant the     *)
(* theorems are equations between functions, so that they also rewrite an    *)
(* operation that is not applied to all its arguments.                       *)
(* ========================================================================= *)

needs "Algebra/vectorspaces.ml";;
needs "Algebra/matrix_groups.ml";;
needs "Algebra/matrix_modules.ml";;
needs "Multivariate/determinants.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The vectors over real_ring: every real^N is one, and the zero vector,     *)
(* negation, sum, difference, scalar multiple and the standard basis are     *)
(* those of Multivariate/vectors.ml. Their group ring_vector_group real_ring *)
(* is the additive group of real^N, and its finite sums are vsum.            *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_REAL_RING = prove
 (`!v:real^N. ring_vector real_ring v`,
  REWRITE_TAC[ring_vector; REAL_RING_CLAUSES; IN_UNIV]);;

let RING_VECTOR_0_REAL_RING = prove
 (`ring_vector_0 real_ring:real^N = vec 0`,
  REWRITE_TAC[ring_vector_0; vec; REAL_RING_CLAUSES]);;

let RING_VECTOR_NEG_REAL_RING = prove
 (`ring_vector_neg real_ring:real^N->real^N = (--)`,
  REWRITE_TAC[FUN_EQ_THM; ring_vector_neg; vector_neg; REAL_RING_CLAUSES]);;

let RING_VECTOR_ADD_REAL_RING = prove
 (`ring_vector_add real_ring:real^N->real^N->real^N = (+)`,
  REWRITE_TAC[FUN_EQ_THM; ring_vector_add; vector_add; REAL_RING_CLAUSES]);;

let RING_VECTOR_SUB_REAL_RING = prove
 (`ring_vector_sub real_ring:real^N->real^N->real^N = (-)`,
  REWRITE_TAC[FUN_EQ_THM; ring_vector_sub; vector_sub; REAL_RING_SUB]);;

let RING_VECTOR_CMUL_REAL_RING = prove
 (`ring_vector_cmul real_ring:real->real^N->real^N = (%)`,
  REWRITE_TAC[FUN_EQ_THM; ring_vector_cmul; vector_mul; REAL_RING_CLAUSES]);;

let RING_VECTOR_BASIS_REAL_RING = prove
 (`ring_vector_basis real_ring:num->real^N = basis`,
  REWRITE_TAC[FUN_EQ_THM; ring_vector_basis; basis; REAL_RING_CLAUSES]);;

let RING_VECTOR_GROUP_REAL_RING = prove
 (`group_carrier(ring_vector_group real_ring:(real^N)group) = (:real^N) /\
   group_id(ring_vector_group real_ring:(real^N)group) = vec 0 /\
   group_inv(ring_vector_group real_ring:(real^N)group) = (--) /\
   group_mul(ring_vector_group real_ring:(real^N)group) = (+)`,
  REWRITE_TAC[RING_VECTOR_GROUP; RING_VECTOR_REAL_RING; UNIV_GSPEC;
              RING_VECTOR_0_REAL_RING; RING_VECTOR_NEG_REAL_RING;
              RING_VECTOR_ADD_REAL_RING]);;

let GROUP_SUM_RING_VECTOR_GROUP_REAL_RING = prove
 (`!s (f:K->real^N).
        FINITE s ==> group_sum (ring_vector_group real_ring) s f = vsum s f`,
  SIMP_TAC[CART_EQ; VSUM_COMPONENT; RING_VECTOR_GROUP_SUM_COMPONENT;
           RING_VECTOR_REAL_RING; REAL_RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The vectors real^N as a module over real_ring. The module is              *)
(* ring_vector_module real_ring, the pair of the additive group of real^N    *)
(* and the scalar multiplication (%). Its submodules are the subspaces, its  *)
(* spans, independent sets and dimensions of sets are span, independent and  *)
(* dim, its matroid is euclidean_matroid, and the standard basis is a basis  *)
(* of it. The module homomorphisms from real^M to real^N are the linear      *)
(* maps, the monomorphisms, epimorphisms and isomorphisms the injective,     *)
(* surjective and bijective ones, and the bilinear maps of the modules are   *)
(* the bilinear maps of vectors. (The dimension of the module is             *)
(* dimindex(:N), by MODULE_DIMENSION_RING_VECTOR_MODULE of                   *)
(* Algebra/matrix_modules.ml.)                                               *)
(*                                                                           *)
(* To carry a theorem on modules over to real^N, instantiate it to real_ring *)
(* and ring_vector_module real_ring and rewrite with the theorems of this    *)
(* file. A theorem stated for a pair (G,e) is instantiated to                *)
(* ring_vector_group real_ring and (%), and RING_VECTOR_MODULE_REAL_RING,    *)
(* read from right to left, folds the pair. The usual hypotheses are         *)
(* FIELD_REAL_RING, MODULE_RING_VECTOR_MODULE (for the pair,                 *)
(* MODULE_RING_VECTOR_MODULE_REAL_RING) and                                  *)
(* FINITELY_GENERATED_RING_VECTOR_MODULE.                                    *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_MODULE_REAL_RING = prove
 (`ring_vector_module real_ring =
   (ring_vector_group real_ring:(real^N)group,(%))`,
  REWRITE_TAC[ring_vector_module; RING_VECTOR_CMUL_REAL_RING]);;

let MODULE_RING_VECTOR_MODULE_REAL_RING = prove
 (`module real_ring (ring_vector_group real_ring:(real^N)group,(%))`,
  REWRITE_TAC[GSYM RING_VECTOR_MODULE_REAL_RING;
              MODULE_RING_VECTOR_MODULE]);;

let SUBMODULE_RING_VECTOR_MODULE_REAL_RING = prove
 (`submodule real_ring (ring_vector_module real_ring) =
   (subspace:(real^N->bool)->bool)`,
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `s:real^N->bool` THEN
  REWRITE_TAC[submodule; subgroup_of; RING_VECTOR_MODULE_REAL_RING;
              RING_VECTOR_GROUP_REAL_RING; REAL_RING_CLAUSES; IN_UNIV;
              SUBSET_UNIV; subspace] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real^N` THEN DISCH_TAC THEN
  SUBST1_TAC(VECTOR_ARITH `--x:real^N = --(&1) % x`) THEN
  ASM_SIMP_TAC[]);;

let MODULE_SPAN_RING_VECTOR_MODULE_REAL_RING = prove
 (`module_span real_ring (ring_vector_module real_ring) =
   (span:(real^N->bool)->real^N->bool)`,
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  REWRITE_TAC[module_span; SUBMODULE_RING_VECTOR_MODULE_REAL_RING] THEN
  REWRITE_TAC[RING_VECTOR_MODULE_REAL_RING; RING_VECTOR_GROUP_REAL_RING;
              INTER_UNIV; span; hull]);;

let MODULE_MATROID_RING_VECTOR_MODULE_REAL_RING = prove
 (`module_matroid real_ring (ring_vector_module real_ring) =
   (euclidean_matroid:(real^N)matroid)`,
  REWRITE_TAC[module_matroid; euclidean_matroid;
              MODULE_SPAN_RING_VECTOR_MODULE_REAL_RING] THEN
  REWRITE_TAC[RING_VECTOR_MODULE_REAL_RING; RING_VECTOR_GROUP_REAL_RING]);;

let MODULE_INDEPENDENT_RING_VECTOR_MODULE_REAL_RING = prove
 (`module_independent real_ring (ring_vector_module real_ring) =
   (independent:(real^N->bool)->bool)`,
  REWRITE_TAC[GSYM EUCLIDEAN_MATROID_INDEPENDENT;
              GSYM MODULE_MATROID_RING_VECTOR_MODULE_REAL_RING] THEN
  REWRITE_TAC[FUN_EQ_THM; RING_VECTOR_MODULE_REAL_RING] THEN
  SIMP_TAC[MODULE_MATROID_INDEPENDENT; FIELD_REAL_RING;
           MODULE_RING_VECTOR_MODULE_REAL_RING]);;

let MODULE_BASIS_RING_VECTOR_MODULE_REAL_RING = prove
 (`!b:real^N->bool.
        module_basis real_ring (ring_vector_module real_ring) b <=>
        independent b /\ span b = (:real^N)`,
  REWRITE_TAC[module_basis; MODULE_SPAN_RING_VECTOR_MODULE_REAL_RING;
              MODULE_INDEPENDENT_RING_VECTOR_MODULE_REAL_RING] THEN
  REWRITE_TAC[RING_VECTOR_MODULE_REAL_RING; RING_VECTOR_GROUP_REAL_RING]);;

let MODULE_BASIS_STDBASIS = prove
 (`module_basis real_ring (ring_vector_module real_ring)
     {basis i:real^N | 1 <= i /\ i <= dimindex(:N)}`,
  REWRITE_TAC[MODULE_BASIS_RING_VECTOR_MODULE_REAL_RING;
              INDEPENDENT_STDBASIS; SPAN_STDBASIS]);;

let MODULE_DIM_RING_VECTOR_MODULE_REAL_RING = prove
 (`module_dim real_ring (ring_vector_module real_ring) =
   (dim:(real^N->bool)->num)`,
  REWRITE_TAC[GSYM EUCLIDEAN_MATROID_DIM;
              GSYM MODULE_MATROID_RING_VECTOR_MODULE_REAL_RING] THEN
  REWRITE_TAC[FUN_EQ_THM; RING_VECTOR_MODULE_REAL_RING] THEN
  SIMP_TAC[MODULE_MATROID_DIM; FIELD_REAL_RING;
           MODULE_RING_VECTOR_MODULE_REAL_RING]);;

let MODULE_HOMOMORPHISM_RING_VECTOR_MODULE_REAL_RING = prove
 (`module_homomorphism real_ring
    (ring_vector_module real_ring,ring_vector_module real_ring) =
   (linear:(real^M->real^N)->bool)`,
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM;
              RING_VECTOR_MODULE_REAL_RING; RING_VECTOR_GROUP_REAL_RING;
              REAL_RING_CLAUSES; IN_UNIV; SUBSET_UNIV; linear]);;

let MODULE_MONOMORPHISM_RING_VECTOR_MODULE_REAL_RING = prove
 (`!f:real^M->real^N.
        module_monomorphism real_ring
         (ring_vector_module real_ring,ring_vector_module real_ring) f <=>
        linear f /\ (!x y. f x = f y ==> x = y)`,
  REWRITE_TAC[module_monomorphism; group_monomorphism; GROUP_HOMOMORPHISM;
              MODULE_HOMOMORPHISM_RING_VECTOR_MODULE_REAL_RING] THEN
  REWRITE_TAC[RING_VECTOR_MODULE_REAL_RING; RING_VECTOR_GROUP_REAL_RING;
              IN_UNIV; SUBSET_UNIV] THEN
  MESON_TAC[linear]);;

let MODULE_EPIMORPHISM_RING_VECTOR_MODULE_REAL_RING = prove
 (`!f:real^M->real^N.
        module_epimorphism real_ring
         (ring_vector_module real_ring,ring_vector_module real_ring) f <=>
        linear f /\ (!y. ?x. f x = y)`,
  REWRITE_TAC[module_epimorphism; group_epimorphism; GROUP_HOMOMORPHISM;
              MODULE_HOMOMORPHISM_RING_VECTOR_MODULE_REAL_RING] THEN
  REWRITE_TAC[RING_VECTOR_MODULE_REAL_RING; RING_VECTOR_GROUP_REAL_RING;
              IN_UNIV; SUBSET_UNIV; EXTENSION; IN_IMAGE] THEN
  MESON_TAC[linear]);;

let MODULE_ISOMORPHISM_RING_VECTOR_MODULE_REAL_RING = prove
 (`!f:real^M->real^N.
        module_isomorphism real_ring
         (ring_vector_module real_ring,ring_vector_module real_ring) f <=>
        linear f /\ (!x y. f x = f y ==> x = y) /\ (!y. ?x. f x = y)`,
  GEN_TAC THEN
  REWRITE_TAC[module_isomorphism; module_isomorphisms;
              MODULE_HOMOMORPHISM_RING_VECTOR_MODULE_REAL_RING] THEN
  REWRITE_TAC[RING_VECTOR_MODULE_REAL_RING; RING_VECTOR_GROUP_REAL_RING;
              IN_UNIV] THEN
  EQ_TAC THENL
   [MESON_TAC[]; MESON_TAC[LINEAR_BIJECTIVE_LEFT_RIGHT_INVERSE]]);;

let MODULE_BILINEAR_RING_VECTOR_MODULE_REAL_RING = prove
 (`module_bilinear real_ring
    (ring_vector_module real_ring,ring_vector_module real_ring,
     ring_vector_module real_ring) =
   (bilinear:(real^M->real^N->real^P)->bool)`,
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `b:real^M->real^N->real^P` THEN
  REWRITE_TAC[module_bilinear; bilinear;
              MODULE_HOMOMORPHISM_RING_VECTOR_MODULE_REAL_RING] THEN
  REWRITE_TAC[RING_VECTOR_MODULE_REAL_RING; RING_VECTOR_GROUP_REAL_RING;
              IN_UNIV; ETA_AX; CONJ_ACI]);;

(* ------------------------------------------------------------------------- *)
(* The matrices over real_ring: every real^N^M is one, and the constants of  *)
(* Algebra/matrix_groups.ml and Algebra/matrix_modules.ml at real_ring are   *)
(* those of Multivariate/: zero and identity matrix, negation, sum,          *)
(* difference, scalar multiple, product, transpose, determinant, trace, the  *)
(* product of a matrix and a vector, and the matrix of a map; the scalar     *)
(* matrix of c is c %% mat 1. The equations are between the functions, so    *)
(* that they also rewrite, for example, ring_matrix_mul real_ring in         *)
(* group_mul (general_linear_group real_ring) = ring_matrix_mul real_ring.   *)
(* The 2 x 2 matrix ring_mat2 a b c d is vector[vector[a;b]; vector[c;d]],   *)
(* for entries of any type.                                                  *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_REAL_RING = prove
 (`!m:real^N^M. ring_matrix real_ring m`,
  REWRITE_TAC[ring_matrix; REAL_RING_CLAUSES; IN_UNIV]);;

let RING_MATRIX_0_REAL_RING = prove
 (`ring_matrix_0 real_ring:real^N^M = mat 0`,
  REWRITE_TAC[ring_matrix_0; mat; REAL_RING_CLAUSES; COND_ID]);;

let RING_MATRIX_1_REAL_RING = prove
 (`ring_matrix_1 real_ring:real^N^N = mat 1`,
  REWRITE_TAC[ring_matrix_1; mat; REAL_RING_CLAUSES]);;

let RING_MATRIX_NEG_REAL_RING = prove
 (`ring_matrix_neg real_ring:real^N^M->real^N^M = (--)`,
  REWRITE_TAC[FUN_EQ_THM; ring_matrix_neg; matrix_neg; REAL_RING_CLAUSES]);;

let RING_MATRIX_ADD_REAL_RING = prove
 (`ring_matrix_add real_ring:real^N^M->real^N^M->real^N^M = (+)`,
  REWRITE_TAC[FUN_EQ_THM; ring_matrix_add; matrix_add; REAL_RING_CLAUSES]);;

let RING_MATRIX_SUB_REAL_RING = prove
 (`ring_matrix_sub real_ring:real^N^M->real^N^M->real^N^M = (-)`,
  REWRITE_TAC[FUN_EQ_THM; ring_matrix_sub; matrix_sub; REAL_RING_SUB]);;

let RING_MATRIX_CMUL_REAL_RING = prove
 (`ring_matrix_cmul real_ring:real->real^N^M->real^N^M = (%%)`,
  REWRITE_TAC[FUN_EQ_THM; ring_matrix_cmul; matrix_cmul;
              REAL_RING_CLAUSES]);;

let RING_MATRIX_MUL_REAL_RING = prove
 (`ring_matrix_mul real_ring =
   (matrix_mul:real^N^M->real^P^N->real^P^M)`,
  REWRITE_TAC[FUN_EQ_THM; ring_matrix_mul; matrix_mul; REAL_RING_SUM;
              REAL_RING_CLAUSES]);;

let RING_MATRIX_TRANSP_REAL_RING = prove
 (`(ring_matrix_transp:real^N^M->real^M^N) = transp`,
  REWRITE_TAC[FUN_EQ_THM; ring_matrix_transp; transp]);;

let RING_MATRIX_SCALAR_REAL_RING = prove
 (`!c. ring_matrix_scalar real_ring c:real^N^N = c %% mat 1`,
  SIMP_TAC[CART_EQ; ring_matrix_scalar; matrix_cmul; mat; LAMBDA_BETA;
           REAL_RING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC);;

let RING_MATRIX_DET_REAL_RING = prove
 (`ring_matrix_det real_ring = (det:real^N^N->real)`,
  REWRITE_TAC[FUN_EQ_THM; ring_matrix_det; ring_det; det; ring_sign; sign;
              REAL_RING_SUM; REAL_RING_PRODUCT; REAL_RING_CLAUSES]);;

let RING_MATRIX_TRACE_REAL_RING = prove
 (`ring_matrix_trace real_ring = (trace:real^N^N->real)`,
  REWRITE_TAC[FUN_EQ_THM; ring_matrix_trace; trace; REAL_RING_SUM]);;

let RING_MATRIX_VECTOR_MUL_REAL_RING = prove
 (`ring_matrix_vector_mul real_ring =
   (matrix_vector_mul:real^N^M->real^N->real^M)`,
  REWRITE_TAC[FUN_EQ_THM; ring_matrix_vector_mul; matrix_vector_mul;
              REAL_RING_SUM; REAL_RING_CLAUSES]);;

let RING_MATRIX_OF_REAL_RING = prove
 (`ring_matrix_of real_ring = (matrix:(real^N->real^M)->real^N^M)`,
  REWRITE_TAC[FUN_EQ_THM; ring_matrix_of; matrix;
              RING_VECTOR_BASIS_REAL_RING]);;

let RING_MAT2_VECTOR = prove
 (`!a b c d:A. ring_mat2 a b c d = vector[vector[a;b]; vector[c;d]]`,
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; RING_MAT2_COMPONENT; VECTOR_2]);;

(* ------------------------------------------------------------------------- *)
(* Inverses and the linear groups. A real matrix has a unit determinant iff  *)
(* it is invertible; ring_matrix_inv real_ring m is the transposed matrix of *)
(* cofactors divided by the determinant, hence matrix_inv m if m is          *)
(* invertible and the zero matrix otherwise, where matrix_inv m is the       *)
(* pseudoinverse, so that the two inverses agree exactly for the invertible  *)
(* matrices and the zero matrix. So general_linear_group real_ring consists  *)
(* of the invertible matrices and special_linear_group real_ring of the      *)
(* matrices with determinant 1, with mat 1, matrix_inv and ** as identity,   *)
(* inverse and operation, and the orthogonal and the rotation matrices form  *)
(* subgroups of them.                                                        *)
(* ------------------------------------------------------------------------- *)

let RING_UNIT_MATRIX_DET_REAL_RING = prove
 (`!m:real^N^N.
        ring_unit real_ring (ring_matrix_det real_ring m) <=> invertible m`,
  SIMP_TAC[FIELD_UNIT; FIELD_REAL_RING; REAL_RING_CLAUSES; IN_UNIV;
           RING_MATRIX_DET_REAL_RING; INVERTIBLE_DET_NZ]);;

let RING_MATRIX_INV_REAL_RING_COFACTOR = prove
 (`!m:real^N^N.
        ring_matrix_inv real_ring m = inv(det m) %% transp(cofactor m)`,
  SIMP_TAC[CART_EQ; RING_MATRIX_INV_COMPONENT; MATRIX_CMUL_COMPONENT;
           TRANSP_COMPONENT; COFACTOR_ROW; LAMBDA_BETA; ring_cofactor;
           GSYM RING_MATRIX_DET_REAL_RING; REAL_RING_INV;
           REAL_RING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[ring_matrix_det] THEN
  MATCH_MP_TAC RING_DET_EQ THEN SIMP_TAC[IN_NUMSEG; LAMBDA_BETA]);;

let RING_MATRIX_INV_REAL_RING = prove
 (`!m:real^N^N. invertible m ==> ring_matrix_inv real_ring m = matrix_inv m`,
  SIMP_TAC[RING_MATRIX_INV_REAL_RING_COFACTOR; MATRIX_INV_COFACTOR;
           INVERTIBLE_DET_NZ]);;

let RING_MATRIX_INV_REAL_RING_EQ = prove
 (`!m:real^N^N.
        ring_matrix_inv real_ring m = matrix_inv m <=>
        invertible m \/ m = mat 0`,
  GEN_TAC THEN ASM_CASES_TAC `invertible(m:real^N^N)` THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_REAL_RING] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INVERTIBLE_DET_NZ]) THEN
  GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ] THEN
  ASM_REWRITE_TAC[RING_MATRIX_INV_REAL_RING_COFACTOR; REAL_INV_0;
                  MATRIX_CMUL_LZERO; MATRIX_INV_EQ_0]);;

let GENERAL_LINEAR_GROUP_REAL_RING = prove
 (`group_carrier(general_linear_group real_ring:(real^N^N)group) =
     {m | invertible m} /\
   group_id(general_linear_group real_ring:(real^N^N)group) = mat 1 /\
   (!m:real^N^N.
        invertible m
        ==> group_inv(general_linear_group real_ring) m = matrix_inv m) /\
   (!m1 m2:real^N^N.
        group_mul(general_linear_group real_ring) m1 m2 = m1 ** m2)`,
  SIMP_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_REAL_RING;
           RING_UNIT_MATRIX_DET_REAL_RING; RING_MATRIX_1_REAL_RING;
           RING_MATRIX_INV_REAL_RING; RING_MATRIX_MUL_REAL_RING]);;

let SPECIAL_LINEAR_GROUP_REAL_RING = prove
 (`group_carrier(special_linear_group real_ring:(real^N^N)group) =
     {m | det m = &1} /\
   group_id(special_linear_group real_ring:(real^N^N)group) = mat 1 /\
   (!m:real^N^N.
        det m = &1
        ==> group_inv(special_linear_group real_ring) m = matrix_inv m) /\
   (!m1 m2:real^N^N.
        group_mul(special_linear_group real_ring) m1 m2 = m1 ** m2)`,
  SIMP_TAC[SPECIAL_LINEAR_GROUP; RING_MATRIX_REAL_RING;
           RING_MATRIX_DET_REAL_RING; REAL_RING_CLAUSES;
           RING_MATRIX_1_REAL_RING; RING_MATRIX_MUL_REAL_RING] THEN
  SIMP_TAC[RING_MATRIX_INV_REAL_RING; INVERTIBLE_DET_NZ; REAL_OF_NUM_EQ;
           ARITH_EQ]);;

let ORTHOGONAL_MATRIX_SUBGROUP_OF_GENERAL_LINEAR_GROUP = prove
 (`{m:real^N^N | orthogonal_matrix m} subgroup_of
   general_linear_group real_ring`,
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM;
           ORTHOGONAL_MATRIX_IMP_INVERTIBLE; ORTHOGONAL_MATRIX_ID;
           ORTHOGONAL_MATRIX_INV_EQ; ORTHOGONAL_MATRIX_MUL]);;

let ROTATION_MATRIX_SUBGROUP_OF_SPECIAL_LINEAR_GROUP = prove
 (`{m:real^N^N | rotation_matrix m} subgroup_of
   special_linear_group real_ring`,
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM; rotation_matrix] THEN
  SIMP_TAC[SPECIAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM;
           ORTHOGONAL_MATRIX_ID; ORTHOGONAL_MATRIX_INV_EQ;
           ORTHOGONAL_MATRIX_MUL; DET_I; DET_MUL; DET_MATRIX_INV;
           REAL_MUL_LID; REAL_INV_1]);;
