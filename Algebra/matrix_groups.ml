(* ========================================================================= *)
(* Matrices over a commutative ring, and the linear groups GL_N(r), SL_N(r), *)
(* PGL_N(r) and PSL_N(r).                                                    *)
(*                                                                           *)
(* A matrix with M rows and N columns is an element of the type A^N^M, and   *)
(* ring_matrix r m says that its entries are in the carrier of the ring r;   *)
(* likewise ring_vector r v for a column vector v:A^N. The operations take   *)
(* the ring as their first argument, as in ring_matrix_mul r m1 m2 and       *)
(* ring_matrix_vector_mul r m v. The determinant ring_matrix_det r m is      *)
(* ring_det of Library/ring_det.ml on the indices 1..N, and                  *)
(* ring_matrix_inv r m is the transposed matrix of cofactors times the       *)
(* inverse of the determinant.                                               *)
(*                                                                           *)
(*   general_linear_group r            = GL_N(r): the N x N matrices over r  *)
(*                                       whose determinant is a unit         *)
(*   special_linear_group r            = SL_N(r): those of determinant 1     *)
(*   projective_general_linear_group r = PGL_N(r): GL_N(r) modulo the        *)
(*                                       scalar matrices c with c a unit     *)
(*   projective_special_linear_group r = PSL_N(r): SL_N(r) modulo the        *)
(*                                       scalar matrices c with c^N = 1      *)
(*                                                                           *)
(* Main results: the determinant is multiplicative (RING_MATRIX_DET_MUL); a  *)
(* matrix whose determinant is a unit has ring_matrix_inv r m as its inverse *)
(* on both sides, and a one-sided inverse is the inverse                     *)
(* (RING_MATRIX_MUL_EQ_1); the determinant is a homomorphism of GL_N(r) onto *)
(* the unit group of r (GROUP_EPIMORPHISM_RING_MATRIX_DET) with kernel       *)
(* SL_N(r); trace, determinant and characteristic polynomial are unchanged   *)
(* by conjugation; the centre of GL_N(r) consists of its scalar matrices     *)
(* (GROUP_CENTRE_GENERAL_LINEAR_GROUP), and likewise for SL_N(r); the        *)
(* relations between transvections; the Bruhat normal form in SL_2(r)        *)
(* (SPECIAL_LINEAR_GROUP_MAT2_BRUHAT); GL_N(r) acts on the column vectors;   *)
(* over a field the eigenvalues of a matrix are the zeros of its             *)
(* characteristic polynomial (RING_MATRIX_EIGENVALUE_CHARPOLY).              *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/ring_det.ml";;

(* ------------------------------------------------------------------------- *)
(* Two tactics for the proofs with components and sums.                      *)
(*                                                                           *)
(* INDEX_INRANGE_TAC `i:num` adds to the assumptions, for each dimension N   *)
(* at which the goal indexes a vector by i, a number k in the range of the   *)
(* index, 1 <= k and k <= dimindex(:N), with x$i = x$k for all x of each     *)
(* type of vectors of that dimension that the goal indexes by i. With it a   *)
(* rule for the components that does not test the number i itself is proved  *)
(* for all i, in the range or not.                                           *)
(*                                                                           *)
(* RING_SUM_SIMP_TAC is SIMP_TAC with the congruence rule                    *)
(* RING_SUM_NUMSEG_CONG for ring_sum over a..b put in, so that under a sum   *)
(* the summation index is known to be in range; ASM RING_SUM_SIMP_TAC uses   *)
(* the assumptions as well. The rule is given to this tactic only: it is not *)
(* one of the basic congruences of the simplifier.                           *)
(* ------------------------------------------------------------------------- *)

let (INDEX_INRANGE_TAC:term->tactic) =
  let representative = prove
   (`!i. ?k. 1 <= k /\ k <= dimindex(:N) /\
              (finite_index i:N finite_image) = finite_index k`,
    GEN_TAC THEN
    MP_TAC(ISPEC `finite_index i:N finite_image` FINITE_INDEX_WORKS) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[]) in
  let lookup = prove
   (`!i k. (finite_index i:N finite_image) = finite_index k
           ==> !x:A^N. x$i = x$k`,
    SIMP_TAC[finite_index]) in
  fun i (_,w as gl) ->
    let access t = is_binary "$" t && rand t = i in
    let tys = setify(map (type_of o lhand) (find_terms access w)) in
    if tys = [] then failwith "INDEX_INRANGE_TAC: no indexed component" else
    let dimension ty = last(snd(dest_type ty)) in
    let introduce d =
      let add_lookups th =
        MAP_EVERY
         (fun ty ->
            let eq = INST_TYPE (type_match `:A^N` ty []) lookup in
            ASSUME_TAC(MATCH_MP eq th))
         (filter (fun ty -> dimension ty = d) tys) in
      CHOOSE_THEN
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC add_lookups))
        (SPEC i (INST_TYPE [d,`:N`] representative)) in
    MAP_EVERY introduce (setify(map dimension tys)) gl;;

let RING_SUM_SIMP_TAC thl =
  CONV_TAC(SIMPLIFY_CONV
   (ss_of_congs [SPEC_ALL RING_SUM_NUMSEG_CONG] (basic_ss [])) thl);;

(* ------------------------------------------------------------------------- *)
(* Matrices over a ring: entries, products, the identity, determinants.      *)
(* A rule for the components m$i$j has bounds on i and j only where it tests *)
(* the numbers themselves, as for the identity matrix: an index out of range *)
(* gives the same component as some index in the range. So ring_matrix r m   *)
(* says of every m$i$j, in the range or not, that it is in the carrier of r  *)
(* (RING_MATRIX_COMPONENTS).                                                 *)
(* ------------------------------------------------------------------------- *)

let ring_matrix = new_definition
 `ring_matrix (r:A ring) (m:A^N^M) <=>
        !i j. 1 <= i /\ i <= dimindex(:M) /\ 1 <= j /\ j <= dimindex(:N)
              ==> m$i$j IN ring_carrier r`;;

let ring_matrix_mul = new_definition
 `(ring_matrix_mul (r:A ring) (m1:A^N^M) (m2:A^P^N)):A^P^M =
        lambda i j. ring_sum r (1..dimindex(:N))
                               (\k. ring_mul r (m1$i$k) (m2$k$j))`;;

let ring_matrix_1 = new_definition
 `(ring_matrix_1 (r:A ring)):A^N^N =
        lambda i j. if i = j then ring_1 r else ring_0 r`;;

let ring_matrix_det = new_definition
 `ring_matrix_det (r:A ring) (m:A^N^N) =
        ring_det r (1..dimindex(:N)) (\i j. m$i$j)`;;

let RING_MATRIX_COMPONENTS = prove
 (`!r (m:A^N^M). ring_matrix r m <=> !i j. m$i$j IN ring_carrier r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN EQ_TAC THENL
   [DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    MAP_EVERY INDEX_INRANGE_TAC [`i:num`; `j:num`] THEN ASM_SIMP_TAC[];
    SIMP_TAC[]]);;

let RING_MATRIX_MUL_COMPONENT = prove
 (`!r (m1:A^N^M) (m2:A^P^N) i j.
        (ring_matrix_mul r m1 m2)$i$j =
        ring_sum r (1..dimindex(:N)) (\k. ring_mul r (m1$i$k) (m2$k$j))`,
  REPEAT GEN_TAC THEN MAP_EVERY INDEX_INRANGE_TAC [`i:num`; `j:num`] THEN
  ASM_SIMP_TAC[ring_matrix_mul; LAMBDA_BETA]);;

let RING_MATRIX_1_COMPONENT = prove
 (`!r i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
           ==> ((ring_matrix_1 r):A^N^N)$i$j =
               if i = j then ring_1 r else ring_0 r`,
  SIMP_TAC[ring_matrix_1; LAMBDA_BETA]);;

let RING_MATRIX_MUL = prove
 (`!r (m1:A^N^M) (m2:A^P^N). ring_matrix r (ring_matrix_mul r m1 m2)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_MUL_COMPONENT; RING_SUM]);;

let RING_MATRIX_1 = prove
 (`!r:A ring. ring_matrix r ((ring_matrix_1 r):A^N^N)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_1_COMPONENT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

let RING_MATRIX_DET = prove
 (`!r (m:A^N^N). ring_matrix_det r m IN ring_carrier r`,
  REWRITE_TAC[ring_matrix_det; RING_DET]);;

(* The determinant of a matrix given by its entries is ring_det of the entry *)
(* function, so that the theorems of Library/ring_det.ml apply directly.     *)
let RING_MATRIX_DET_LAMBDA = prove
 (`!r (f:num->num->A).
        ring_matrix_det r ((lambda i j. f i j):A^N^N) =
        ring_det r (1..dimindex(:N)) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix_det] THEN
  MATCH_MP_TAC RING_DET_EQ THEN SIMP_TAC[IN_NUMSEG; LAMBDA_BETA]);;

let RING_MATRIX_DET_1 = prove
 (`!r:A ring. ring_matrix_det r ((ring_matrix_1 r):A^N^N) = ring_1 r`,
  REWRITE_TAC[ring_matrix_1; RING_MATRIX_DET_LAMBDA] THEN
  SIMP_TAC[RING_DET_I; FINITE_NUMSEG]);;

(* ------------------------------------------------------------------------- *)
(* Products of matrices: associativity, the identity, the determinant of a   *)
(* product.                                                                  *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MUL_ASSOC = prove
 (`!r (m1:A^N^M) (m2:A^P^N) (m3:A^Q^P).
        ring_matrix r m1 /\ ring_matrix r m2 /\ ring_matrix r m3
        ==> ring_matrix_mul r m1 (ring_matrix_mul r m2 m3) =
            ring_matrix_mul r (ring_matrix_mul r m1 m2) m3`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_mul; LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[GSYM RING_SUM_LMUL; GSYM RING_SUM_RMUL; FINITE_NUMSEG;
                        IN_NUMSEG; RING_MUL; RING_MUL_ASSOC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o rand o snd) THEN
  ASM RING_SUM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL]);;

let RING_MATRIX_MUL_LID = prove
 (`!r (m:A^N^M).
        ring_matrix r m ==> ring_matrix_mul r (ring_matrix_1 r) m = m`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_mul; ring_matrix_1; LAMBDA_BETA;
                        RING_SUM_DELTA_MUL; IN_NUMSEG]);;

let RING_MATRIX_MUL_RID = prove
 (`!r (m:A^N^M).
        ring_matrix r m ==> ring_matrix_mul r m (ring_matrix_1 r) = m`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_mul; ring_matrix_1; LAMBDA_BETA;
                        RING_SUM_DELTA_MUL; IN_NUMSEG]);;

let RING_MATRIX_DET_MUL = prove
 (`!r (m1:A^N^N) m2.
        ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_det r (ring_matrix_mul r m1 m2) =
            ring_mul r (ring_matrix_det r m1) (ring_matrix_det r m2)`,
  REWRITE_TAC[ring_matrix_mul; RING_MATRIX_DET_LAMBDA] THEN
  REWRITE_TAC[ring_matrix; ring_matrix_det] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_DET_MUL THEN ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG]);;

(* ------------------------------------------------------------------------- *)
(* The zero matrix, negation, sums, differences and scalar multiples, entry  *)
(* by entry: their laws, the distributive laws for the product, and the      *)
(* determinant of a scalar multiple, det(c m) = c^N det(m).                  *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_0 = new_definition
 `(ring_matrix_0 (r:A ring)):A^N^M = lambda i j. ring_0 r`;;

let ring_matrix_neg = new_definition
 `(ring_matrix_neg (r:A ring) (m:A^N^M)):A^N^M =
        lambda i j. ring_neg r (m$i$j)`;;

let ring_matrix_add = new_definition
 `(ring_matrix_add (r:A ring) (m1:A^N^M) (m2:A^N^M)):A^N^M =
        lambda i j. ring_add r (m1$i$j) (m2$i$j)`;;

let ring_matrix_sub = new_definition
 `(ring_matrix_sub (r:A ring) (m1:A^N^M) (m2:A^N^M)):A^N^M =
        lambda i j. ring_sub r (m1$i$j) (m2$i$j)`;;

let ring_matrix_cmul = new_definition
 `(ring_matrix_cmul (r:A ring) (c:A) (m:A^N^M)):A^N^M =
        lambda i j. ring_mul r c (m$i$j)`;;

let RING_MATRIX_0_COMPONENT = prove
 (`!r i j. ((ring_matrix_0 r):A^N^M)$i$j = ring_0 r`,
  REPEAT GEN_TAC THEN MAP_EVERY INDEX_INRANGE_TAC [`i:num`; `j:num`] THEN
  ASM_SIMP_TAC[ring_matrix_0; LAMBDA_BETA]);;

let RING_MATRIX_NEG_COMPONENT = prove
 (`!r (m:A^N^M) i j. (ring_matrix_neg r m)$i$j = ring_neg r (m$i$j)`,
  REPEAT GEN_TAC THEN MAP_EVERY INDEX_INRANGE_TAC [`i:num`; `j:num`] THEN
  ASM_SIMP_TAC[ring_matrix_neg; LAMBDA_BETA]);;

let RING_MATRIX_ADD_COMPONENT = prove
 (`!r (m1:A^N^M) m2 i j.
        (ring_matrix_add r m1 m2)$i$j = ring_add r (m1$i$j) (m2$i$j)`,
  REPEAT GEN_TAC THEN MAP_EVERY INDEX_INRANGE_TAC [`i:num`; `j:num`] THEN
  ASM_SIMP_TAC[ring_matrix_add; LAMBDA_BETA]);;

let RING_MATRIX_SUB_COMPONENT = prove
 (`!r (m1:A^N^M) m2 i j.
        (ring_matrix_sub r m1 m2)$i$j = ring_sub r (m1$i$j) (m2$i$j)`,
  REPEAT GEN_TAC THEN MAP_EVERY INDEX_INRANGE_TAC [`i:num`; `j:num`] THEN
  ASM_SIMP_TAC[ring_matrix_sub; LAMBDA_BETA]);;

let RING_MATRIX_CMUL_COMPONENT = prove
 (`!r c (m:A^N^M) i j. (ring_matrix_cmul r c m)$i$j = ring_mul r c (m$i$j)`,
  REPEAT GEN_TAC THEN MAP_EVERY INDEX_INRANGE_TAC [`i:num`; `j:num`] THEN
  ASM_SIMP_TAC[ring_matrix_cmul; LAMBDA_BETA]);;

let RING_MATRIX_0 = prove
 (`!r:A ring. ring_matrix r ((ring_matrix_0 r):A^N^M)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_0_COMPONENT; RING_0]);;

let RING_MATRIX_NEG = prove
 (`!r (m:A^N^M). ring_matrix r m ==> ring_matrix r (ring_matrix_neg r m)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_NEG_COMPONENT; RING_NEG]);;

let RING_MATRIX_ADD = prove
 (`!r (m1:A^N^M) m2.
        ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix r (ring_matrix_add r m1 m2)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_ADD_COMPONENT; RING_ADD]);;

let RING_MATRIX_SUB = prove
 (`!r (m1:A^N^M) m2.
        ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix r (ring_matrix_sub r m1 m2)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_SUB_COMPONENT; RING_SUB]);;

let RING_MATRIX_CMUL = prove
 (`!r c (m:A^N^M).
        c IN ring_carrier r /\ ring_matrix r m
        ==> ring_matrix r (ring_matrix_cmul r c m)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_CMUL_COMPONENT; RING_MUL]);;

(* A linear law between matrices is the same law for their entries, where    *)
(* RING_TAC proves it: RING_MATRIX_ARITH_TAC does that for laws of the zero  *)
(* matrix, negation, sums, differences and scalar multiples.                 *)

let RING_MATRIX_ARITH_TAC =
  REWRITE_TAC[RING_MATRIX_COMPONENTS; CART_EQ_FULL; RING_MATRIX_0_COMPONENT;
              RING_MATRIX_NEG_COMPONENT; RING_MATRIX_ADD_COMPONENT;
              RING_MATRIX_SUB_COMPONENT; RING_MATRIX_CMUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN RING_TAC;;

let RING_MATRIX_ADD_SYM = prove
 (`!r (m1:A^N^M) m2.
        ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_add r m1 m2 = ring_matrix_add r m2 m1`,
  RING_MATRIX_ARITH_TAC);;

let RING_MATRIX_ADD_ASSOC = prove
 (`!r (m1:A^N^M) m2 m3.
        ring_matrix r m1 /\ ring_matrix r m2 /\ ring_matrix r m3
        ==> ring_matrix_add r m1 (ring_matrix_add r m2 m3) =
            ring_matrix_add r (ring_matrix_add r m1 m2) m3`,
  RING_MATRIX_ARITH_TAC);;

let RING_MATRIX_ADD_LZERO = prove
 (`!r (m:A^N^M).
        ring_matrix r m ==> ring_matrix_add r (ring_matrix_0 r) m = m`,
  RING_MATRIX_ARITH_TAC);;

let RING_MATRIX_ADD_RZERO = prove
 (`!r (m:A^N^M).
        ring_matrix r m ==> ring_matrix_add r m (ring_matrix_0 r) = m`,
  RING_MATRIX_ARITH_TAC);;

let RING_MATRIX_ADD_LNEG = prove
 (`!r (m:A^N^M).
        ring_matrix r m
        ==> ring_matrix_add r (ring_matrix_neg r m) m = ring_matrix_0 r`,
  RING_MATRIX_ARITH_TAC);;

let RING_MATRIX_ADD_RNEG = prove
 (`!r (m:A^N^M).
        ring_matrix r m
        ==> ring_matrix_add r m (ring_matrix_neg r m) = ring_matrix_0 r`,
  RING_MATRIX_ARITH_TAC);;

let RING_MATRIX_NEG_NEG = prove
 (`!r (m:A^N^M).
        ring_matrix r m ==> ring_matrix_neg r (ring_matrix_neg r m) = m`,
  RING_MATRIX_ARITH_TAC);;

let RING_MATRIX_NEG_0 = prove
 (`!r:A ring. ring_matrix_neg r (ring_matrix_0 r):A^N^M = ring_matrix_0 r`,
  RING_MATRIX_ARITH_TAC);;

let RING_MATRIX_SUB_ADD_NEG = prove
 (`!r (m1:A^N^M) m2.
        ring_matrix_sub r m1 m2 = ring_matrix_add r m1 (ring_matrix_neg r m2)`,
  SIMP_TAC[CART_EQ; RING_MATRIX_SUB_COMPONENT; RING_MATRIX_ADD_COMPONENT;
           RING_MATRIX_NEG_COMPONENT; ring_sub]);;

let RING_MATRIX_SUB_REFL = prove
 (`!r (m:A^N^M). ring_matrix r m ==> ring_matrix_sub r m m = ring_matrix_0 r`,
  RING_MATRIX_ARITH_TAC);;

let RING_MATRIX_SUB_EQ_0 = prove
 (`!r (m1:A^N^M) m2.
        ring_matrix r m1 /\ ring_matrix r m2
        ==> (ring_matrix_sub r m1 m2 = ring_matrix_0 r <=> m1 = m2)`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_SUB_COMPONENT; RING_MATRIX_0_COMPONENT] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0]);;

let RING_MATRIX_CMUL_LID = prove
 (`!r (m:A^N^M). ring_matrix r m ==> ring_matrix_cmul r (ring_1 r) m = m`,
  RING_MATRIX_ARITH_TAC);;

let RING_MATRIX_CMUL_LZERO = prove
 (`!r (m:A^N^M).
        ring_matrix r m ==> ring_matrix_cmul r (ring_0 r) m = ring_matrix_0 r`,
  RING_MATRIX_ARITH_TAC);;

let RING_MATRIX_CMUL_RZERO = prove
 (`!r c:A.
        c IN ring_carrier r
        ==> ring_matrix_cmul r c (ring_matrix_0 r):A^N^M = ring_matrix_0 r`,
  RING_MATRIX_ARITH_TAC);;

let RING_MATRIX_CMUL_ASSOC = prove
 (`!r c d (m:A^N^M).
        c IN ring_carrier r /\ d IN ring_carrier r /\ ring_matrix r m
        ==> ring_matrix_cmul r c (ring_matrix_cmul r d m) =
            ring_matrix_cmul r (ring_mul r c d) m`,
  RING_MATRIX_ARITH_TAC);;

let RING_MATRIX_CMUL_ADD_LDISTRIB = prove
 (`!r c (m1:A^N^M) m2.
        c IN ring_carrier r /\ ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_cmul r c (ring_matrix_add r m1 m2) =
            ring_matrix_add r (ring_matrix_cmul r c m1)
                              (ring_matrix_cmul r c m2)`,
  RING_MATRIX_ARITH_TAC);;

let RING_MATRIX_CMUL_ADD_RDISTRIB = prove
 (`!r c d (m:A^N^M).
        c IN ring_carrier r /\ d IN ring_carrier r /\ ring_matrix r m
        ==> ring_matrix_cmul r (ring_add r c d) m =
            ring_matrix_add r (ring_matrix_cmul r c m)
                              (ring_matrix_cmul r d m)`,
  RING_MATRIX_ARITH_TAC);;

let RING_MATRIX_NEG_MINUS1 = prove
 (`!r (m:A^N^M).
        ring_matrix r m
        ==> ring_matrix_neg r m =
            ring_matrix_cmul r (ring_neg r (ring_1 r)) m`,
  RING_MATRIX_ARITH_TAC);;

let RING_MATRIX_MUL_LZERO = prove
 (`!r (m:A^P^N).
        ring_matrix r m
        ==> ring_matrix_mul r (ring_matrix_0 r:A^N^M) m = ring_matrix_0 r`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MUL_COMPONENT; RING_MATRIX_0_COMPONENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_NUMSEG; RING_MATRIX_0_COMPONENT; RING_MUL_LZERO]);;

let RING_MATRIX_MUL_RZERO = prove
 (`!r (m:A^N^M).
        ring_matrix r m
        ==> ring_matrix_mul r m (ring_matrix_0 r:A^P^N) = ring_matrix_0 r`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MUL_COMPONENT; RING_MATRIX_0_COMPONENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_NUMSEG; RING_MATRIX_0_COMPONENT; RING_MUL_RZERO]);;

let RING_MATRIX_ADD_LDISTRIB = prove
 (`!r (m:A^N^M) (m1:A^P^N) m2.
        ring_matrix r m /\ ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_mul r m (ring_matrix_add r m1 m2) =
            ring_matrix_add r (ring_matrix_mul r m m1)
                              (ring_matrix_mul r m m2)`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_mul; ring_matrix_add; LAMBDA_BETA;
                        GSYM RING_SUM_ADD; FINITE_NUMSEG; IN_NUMSEG; RING_MUL;
                        RING_ADD_LDISTRIB]);;

let RING_MATRIX_ADD_RDISTRIB = prove
 (`!r (m1:A^N^M) m2 (m:A^P^N).
        ring_matrix r m1 /\ ring_matrix r m2 /\ ring_matrix r m
        ==> ring_matrix_mul r (ring_matrix_add r m1 m2) m =
            ring_matrix_add r (ring_matrix_mul r m1 m)
                              (ring_matrix_mul r m2 m)`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_mul; ring_matrix_add; LAMBDA_BETA;
                        GSYM RING_SUM_ADD; FINITE_NUMSEG; IN_NUMSEG; RING_MUL;
                        RING_ADD_RDISTRIB]);;

let RING_MATRIX_MUL_LNEG = prove
 (`!r (m1:A^N^M) (m2:A^P^N).
        ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_mul r (ring_matrix_neg r m1) m2 =
            ring_matrix_neg r (ring_matrix_mul r m1 m2)`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_mul; ring_matrix_neg; LAMBDA_BETA;
                        GSYM RING_SUM_NEG; FINITE_NUMSEG; IN_NUMSEG; RING_MUL;
                        RING_MUL_LNEG]);;

let RING_MATRIX_MUL_RNEG = prove
 (`!r (m1:A^N^M) (m2:A^P^N).
        ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_mul r m1 (ring_matrix_neg r m2) =
            ring_matrix_neg r (ring_matrix_mul r m1 m2)`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_mul; ring_matrix_neg; LAMBDA_BETA;
                        GSYM RING_SUM_NEG; FINITE_NUMSEG; IN_NUMSEG; RING_MUL;
                        RING_MUL_RNEG]);;

let RING_MATRIX_SUB_LDISTRIB = prove
 (`!r (m:A^N^M) (m1:A^P^N) m2.
        ring_matrix r m /\ ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_mul r m (ring_matrix_sub r m1 m2) =
            ring_matrix_sub r (ring_matrix_mul r m m1)
                              (ring_matrix_mul r m m2)`,
  SIMP_TAC[RING_MATRIX_SUB_ADD_NEG; RING_MATRIX_ADD_LDISTRIB; RING_MATRIX_NEG;
           RING_MATRIX_MUL_RNEG]);;

let RING_MATRIX_SUB_RDISTRIB = prove
 (`!r (m1:A^N^M) m2 (m:A^P^N).
        ring_matrix r m1 /\ ring_matrix r m2 /\ ring_matrix r m
        ==> ring_matrix_mul r (ring_matrix_sub r m1 m2) m =
            ring_matrix_sub r (ring_matrix_mul r m1 m)
                              (ring_matrix_mul r m2 m)`,
  SIMP_TAC[RING_MATRIX_SUB_ADD_NEG; RING_MATRIX_ADD_RDISTRIB; RING_MATRIX_NEG;
           RING_MATRIX_MUL_LNEG]);;

let RING_MATRIX_MUL_LMUL = prove
 (`!r c (m1:A^N^M) (m2:A^P^N).
        c IN ring_carrier r /\ ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_mul r (ring_matrix_cmul r c m1) m2 =
            ring_matrix_cmul r c (ring_matrix_mul r m1 m2)`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_mul; ring_matrix_cmul;
                        LAMBDA_BETA; GSYM RING_SUM_LMUL; FINITE_NUMSEG;
                        IN_NUMSEG; RING_MUL; RING_MUL_ASSOC]);;

let RING_MATRIX_MUL_RMUL = prove
 (`!r c (m1:A^N^M) (m2:A^P^N).
        c IN ring_carrier r /\ ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_mul r m1 (ring_matrix_cmul r c m2) =
            ring_matrix_cmul r c (ring_matrix_mul r m1 m2)`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_mul; ring_matrix_cmul;
                        LAMBDA_BETA; GSYM RING_SUM_LMUL; FINITE_NUMSEG;
                        IN_NUMSEG; RING_MUL;
                        RING_RULE `ring_mul (r:A ring) x (ring_mul r c y) =
                                   ring_mul r c (ring_mul r x y)`]);;

let RING_MATRIX_DET_0 = prove
 (`!r:A ring. ring_matrix_det r (ring_matrix_0 r:A^N^N) = ring_0 r`,
  GEN_TAC THEN REWRITE_TAC[ring_matrix_det] THEN
  MATCH_MP_TAC RING_DET_ZERO_ROW THEN EXISTS_TAC `1` THEN
  SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MATRIX_0_COMPONENT; LE_REFL;
           DIMINDEX_GE_1]);;

let RING_MATRIX_DET_CMUL = prove
 (`!r c (m:A^N^N).
        c IN ring_carrier r /\ ring_matrix r m
        ==> ring_matrix_det r (ring_matrix_cmul r c m) =
            ring_mul r (ring_pow r c (dimindex(:N))) (ring_matrix_det r m)`,
  REWRITE_TAC[ring_matrix_cmul; RING_MATRIX_DET_LAMBDA] THEN
  REWRITE_TAC[ring_matrix; ring_matrix_det] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_DET_CMUL; FINITE_NUMSEG; IN_NUMSEG; CARD_NUMSEG_1]);;

(* ------------------------------------------------------------------------- *)
(* The transpose. It reverses products and keeps the determinant.            *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_transp = new_definition
 `(ring_matrix_transp (m:A^N^M)):A^M^N = lambda i j. m$j$i`;;

let RING_MATRIX_TRANSP_COMPONENT = prove
 (`!(m:A^N^M) i j. (ring_matrix_transp m)$i$j = m$j$i`,
  REPEAT GEN_TAC THEN MAP_EVERY INDEX_INRANGE_TAC [`i:num`; `j:num`] THEN
  ASM_SIMP_TAC[ring_matrix_transp; LAMBDA_BETA]);;

let RING_MATRIX_TRANSP = prove
 (`!r (m:A^N^M). ring_matrix r (ring_matrix_transp m) <=> ring_matrix r m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN
  SIMP_TAC[RING_MATRIX_TRANSP_COMPONENT] THEN MESON_TAC[]);;

let RING_MATRIX_TRANSP_TRANSP = prove
 (`!m:A^N^M. ring_matrix_transp(ring_matrix_transp m) = m`,
  SIMP_TAC[CART_EQ; RING_MATRIX_TRANSP_COMPONENT]);;

let RING_MATRIX_TRANSP_EQ = prove
 (`!(m1:A^N^M) m2.
        ring_matrix_transp m1 = ring_matrix_transp m2 <=> m1 = m2`,
  MESON_TAC[RING_MATRIX_TRANSP_TRANSP]);;

let RING_MATRIX_TRANSP_0 = prove
 (`!r:A ring. ring_matrix_transp(ring_matrix_0 r:A^N^M) = ring_matrix_0 r`,
  SIMP_TAC[CART_EQ; RING_MATRIX_TRANSP_COMPONENT; RING_MATRIX_0_COMPONENT]);;

let RING_MATRIX_TRANSP_1 = prove
 (`!r:A ring. ring_matrix_transp(ring_matrix_1 r:A^N^N) = ring_matrix_1 r`,
  SIMP_TAC[CART_EQ; RING_MATRIX_TRANSP_COMPONENT; RING_MATRIX_1_COMPONENT] THEN
  MESON_TAC[]);;

let RING_MATRIX_TRANSP_NEG = prove
 (`!r (m:A^N^M).
        ring_matrix_transp(ring_matrix_neg r m) =
        ring_matrix_neg r (ring_matrix_transp m)`,
  SIMP_TAC[CART_EQ; RING_MATRIX_TRANSP_COMPONENT; RING_MATRIX_NEG_COMPONENT]);;

let RING_MATRIX_TRANSP_ADD = prove
 (`!r (m1:A^N^M) m2.
        ring_matrix_transp(ring_matrix_add r m1 m2) =
        ring_matrix_add r (ring_matrix_transp m1) (ring_matrix_transp m2)`,
  SIMP_TAC[CART_EQ; RING_MATRIX_TRANSP_COMPONENT; RING_MATRIX_ADD_COMPONENT]);;

let RING_MATRIX_TRANSP_SUB = prove
 (`!r (m1:A^N^M) m2.
        ring_matrix_transp(ring_matrix_sub r m1 m2) =
        ring_matrix_sub r (ring_matrix_transp m1) (ring_matrix_transp m2)`,
  SIMP_TAC[CART_EQ; RING_MATRIX_TRANSP_COMPONENT; RING_MATRIX_SUB_COMPONENT]);;

let RING_MATRIX_TRANSP_CMUL = prove
 (`!r c (m:A^N^M).
        ring_matrix_transp(ring_matrix_cmul r c m) =
        ring_matrix_cmul r c (ring_matrix_transp m)`,
  SIMP_TAC[CART_EQ; RING_MATRIX_TRANSP_COMPONENT;
           RING_MATRIX_CMUL_COMPONENT]);;

let RING_MATRIX_TRANSP_MUL = prove
 (`!r (m1:A^N^M) (m2:A^P^N).
        ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_transp(ring_matrix_mul r m1 m2) =
            ring_matrix_mul r (ring_matrix_transp m2) (ring_matrix_transp m1)`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_transp; ring_matrix_mul;
                        LAMBDA_BETA; RING_MUL_SYM]);;

let RING_MATRIX_DET_TRANSP = prove
 (`!r (m:A^N^N).
        ring_matrix_det r (ring_matrix_transp m) = ring_matrix_det r m`,
  REWRITE_TAC[ring_matrix_transp; RING_MATRIX_DET_LAMBDA] THEN
  REWRITE_TAC[ring_matrix_det] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC RING_DET_TRANSP THEN REWRITE_TAC[FINITE_NUMSEG]);;

(* ------------------------------------------------------------------------- *)
(* Powers of a square matrix.                                                *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_pow = new_recursive_definition num_RECURSION
 `ring_matrix_pow (r:A ring) (m:A^N^N) 0 = ring_matrix_1 r /\
  ring_matrix_pow r m (SUC n) = ring_matrix_mul r m (ring_matrix_pow r m n)`;;

let RING_MATRIX_POW = prove
 (`!r (m:A^N^N) n. ring_matrix r (ring_matrix_pow r m n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ring_matrix_pow; RING_MATRIX_1; RING_MATRIX_MUL]);;

let RING_MATRIX_POW_0 = prove
 (`!r (m:A^N^N). ring_matrix_pow r m 0 = ring_matrix_1 r`,
  REWRITE_TAC[ring_matrix_pow]);;

let RING_MATRIX_POW_1 = prove
 (`!r (m:A^N^N). ring_matrix r m ==> ring_matrix_pow r m 1 = m`,
  SIMP_TAC[num_CONV `1`; ring_matrix_pow; RING_MATRIX_MUL_RID]);;

let RING_MATRIX_POW_ONE = prove
 (`!r n. ring_matrix_pow r (ring_matrix_1 r:A^N^N) n = ring_matrix_1 r`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_matrix_pow; RING_MATRIX_1; RING_MATRIX_MUL_LID]);;

let RING_MATRIX_POW_ADD = prove
 (`!r (m:A^N^N) p q.
        ring_matrix r m
        ==> ring_matrix_pow r m (p + q) =
            ring_matrix_mul r (ring_matrix_pow r m p) (ring_matrix_pow r m q)`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_matrix_pow; ADD_CLAUSES; RING_MATRIX_POW;
               RING_MATRIX_MUL_LID] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_POW]);;

let RING_MATRIX_POW_MUL = prove
 (`!r (m:A^N^N) p q.
        ring_matrix r m
        ==> ring_matrix_pow r m (p * q) =
            ring_matrix_pow r (ring_matrix_pow r m p) q`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[RING_MATRIX_POW_0; MULT_CLAUSES] THEN
  ASM_SIMP_TAC[RING_MATRIX_POW_ADD; CONJUNCT2 ring_matrix_pow]);;

let RING_MATRIX_POW_POW = prove
 (`!r (m:A^N^N) p q.
        ring_matrix r m
        ==> ring_matrix_pow r (ring_matrix_pow r m p) q =
            ring_matrix_pow r m (p * q)`,
  SIMP_TAC[RING_MATRIX_POW_MUL]);;

let RING_MATRIX_DET_POW = prove
 (`!r (m:A^N^N) n.
        ring_matrix r m
        ==> ring_matrix_det r (ring_matrix_pow r m n) =
            ring_pow r (ring_matrix_det r m) n`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_matrix_pow; ring_pow; RING_MATRIX_DET_1;
               RING_MATRIX_DET_MUL; RING_MATRIX_POW]);;

(* ------------------------------------------------------------------------- *)
(* The inverse, and the general linear group GL_N(r) of any ring r. The      *)
(* matrix ring_matrix_inv r m is the transposed matrix of cofactors times    *)
(* the inverse of the determinant: the inverse of m on both sides if the     *)
(* determinant is a unit, and the zero matrix if it is not. A matrix with an *)
(* inverse on one side is in GL_N(r) (RING_MATRIX_MUL_EQ_1).                 *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_inv = new_definition
 `(ring_matrix_inv (r:A ring) (m:A^N^N)):A^N^N =
        lambda i j. ring_mul r (ring_inv r (ring_matrix_det r m))
                      (ring_cofactor r (1..dimindex(:N)) (\i j. m$i$j) j i)`;;

let RING_MATRIX_INV_COMPONENT = prove
 (`!r (m:A^N^N) i j.
        1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
        ==> (ring_matrix_inv r m)$i$j =
            ring_mul r (ring_inv r (ring_matrix_det r m))
                       (ring_cofactor r (1..dimindex(:N)) (\i j. m$i$j) j i)`,
  SIMP_TAC[ring_matrix_inv; LAMBDA_BETA]);;

let RING_MATRIX_INV = prove
 (`!r (m:A^N^N). ring_matrix r (ring_matrix_inv r m)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_INV_COMPONENT] THEN
  SIMP_TAC[RING_MUL; RING_INV; RING_MATRIX_DET; RING_COFACTOR]);;

let RING_MATRIX_MUL_RINV = prove
 (`!r (m:A^N^N).
        ring_matrix r m /\ ring_unit r (ring_matrix_det r m)
        ==> ring_matrix_mul r m (ring_matrix_inv r m) = ring_matrix_1 r`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MUL_COMPONENT; RING_MATRIX_1_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`; `\i j. (m:A^N^N)$i$j`;
                 `i:num`; `k:num`] RING_DET_ADJUGATE_ROWS) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; GSYM ring_matrix_det] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `ring_mul r (ring_inv r (ring_matrix_det r (m:A^N^N)))`) THEN
  ASM RING_SUM_SIMP_TAC[ring_matrix_inv; LAMBDA_BETA; GSYM RING_SUM_LMUL;
                        FINITE_NUMSEG; IN_NUMSEG; RING_MUL; RING_INV;
                        RING_MATRIX_DET; RING_COFACTOR; COND_RAND;
                        RING_MUL_LINV; RING_MUL_RZERO;
                        RING_RULE `ring_mul (r:A ring) x (ring_mul r y z) =
                                   ring_mul r y (ring_mul r x z)`]);;

let RING_MATRIX_INV_TRANSP = prove
 (`!r (m:A^N^N).
        ring_matrix_inv r (ring_matrix_transp m) =
        ring_matrix_transp(ring_matrix_inv r m)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_INV_COMPONENT; RING_MATRIX_TRANSP_COMPONENT;
           RING_MATRIX_DET_TRANSP] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_cofactor (r:A ring) (1..dimindex(:N))
                  (\i j. (m:A^N^N)$j$i) j i` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_COFACTOR_EQ THEN
    SIMP_TAC[RING_MATRIX_TRANSP_COMPONENT];
    MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`; `\i j. (m:A^N^N)$i$j`;
                   `j:num`; `i:num`] RING_COFACTOR_TRANSP) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG]]);;

let RING_MATRIX_MUL_LINV = prove
 (`!r (m:A^N^N).
        ring_matrix r m /\ ring_unit r (ring_matrix_det r m)
        ==> ring_matrix_mul r (ring_matrix_inv r m) m = ring_matrix_1 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_matrix_transp(m:A^N^N)`]
        RING_MATRIX_MUL_RINV) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRANSP; RING_MATRIX_DET_TRANSP;
               RING_MATRIX_INV_TRANSP; GSYM RING_MATRIX_TRANSP_MUL;
               RING_MATRIX_INV] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM RING_MATRIX_TRANSP_1] THEN
  REWRITE_TAC[RING_MATRIX_TRANSP_EQ]);;

let RING_MATRIX_DET_INV = prove
 (`!r (m:A^N^N).
        ring_matrix r m /\ ring_unit r (ring_matrix_det r m)
        ==> ring_matrix_det r (ring_matrix_inv r m) =
            ring_inv r (ring_matrix_det r m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_matrix_inv r (m:A^N^N)`; `m:A^N^N`]
                RING_MATRIX_DET_MUL) THEN
  ASM_SIMP_TAC[RING_MATRIX_INV; RING_MATRIX_MUL_LINV; RING_MATRIX_DET_1] THEN
  DISCH_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_LINV_UNIQUE THEN
  ASM_SIMP_TAC[RING_MATRIX_DET]);;

let general_linear_group = new_definition
 `(general_linear_group (r:A ring)):(A^N^N)group =
        group({m | ring_matrix r m /\ ring_unit r (ring_matrix_det r m)},
              ring_matrix_1 r, ring_matrix_inv r, ring_matrix_mul r)`;;

let GENERAL_LINEAR_GROUP = prove
 (`(!r:A ring. group_carrier(general_linear_group r:(A^N^N)group) =
               {m | ring_matrix r m /\ ring_unit r (ring_matrix_det r m)}) /\
   (!r:A ring. group_id(general_linear_group r:(A^N^N)group) =
               ring_matrix_1 r) /\
   (!r:A ring. group_inv(general_linear_group r:(A^N^N)group) =
               ring_matrix_inv r) /\
   (!r:A ring. group_mul(general_linear_group r:(A^N^N)group) =
               ring_matrix_mul r)`,
  REWRITE_TAC[AND_FORALL_THM] THEN GEN_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl general_linear_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM general_linear_group] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[RING_MATRIX_1; RING_MATRIX_DET_1; RING_UNIT_1; RING_MATRIX_INV;
             RING_MATRIX_DET_INV; RING_UNIT_INV; RING_MATRIX_MUL;
             RING_MATRIX_DET_MUL;
             RING_UNIT_MUL; RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL_LID;
             RING_MATRIX_MUL_RID; RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_RINV];
    SIMP_TAC[group_carrier; group_id; group_inv; group_mul]]);;

let IN_GENERAL_LINEAR_GROUP = prove
 (`!(r:A ring) (m:A^N^N).
        m IN group_carrier(general_linear_group r) <=>
        ring_matrix r m /\ ring_unit r (ring_matrix_det r m)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;

let RING_MATRIX_GENERAL_LINEAR_GROUP = prove
 (`!(K:A ring) (g:A^N^N).
        g IN group_carrier(general_linear_group K) ==> ring_matrix K g`,
  SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;

let IN_GENERAL_LINEAR_GROUP_MUL = prove
 (`!(K:A ring) (g:A^N^N) g'.
        g IN group_carrier(general_linear_group K) /\
        g' IN group_carrier(general_linear_group K)
        ==> ring_matrix_mul K g g' IN group_carrier(general_linear_group K)`,
  MESON_TAC[GROUP_MUL; GENERAL_LINEAR_GROUP]);;

let IN_GENERAL_LINEAR_GROUP_1 = prove
 (`!r:A ring.
        ring_matrix_1 r:A^N^N IN group_carrier(general_linear_group r)`,
  MESON_TAC[GROUP_ID; GENERAL_LINEAR_GROUP]);;

let RING_MATRIX_MUL_EQ_1 = prove
 (`!r (m1:A^N^N) m2.
        ring_matrix r m1 /\ ring_matrix r m2 /\
        ring_matrix_mul r m1 m2 = ring_matrix_1 r
        ==> ring_unit r (ring_matrix_det r m1) /\
            ring_unit r (ring_matrix_det r m2) /\
            m2 = ring_matrix_inv r m1 /\
            ring_matrix_mul r m2 m1 = ring_matrix_1 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m1:A^N^N`; `m2:A^N^N`] RING_MATRIX_DET_MUL) THEN
  ASM_REWRITE_TAC[RING_MATRIX_DET_1] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN
   `ring_unit r (ring_matrix_det r (m1:A^N^N)) /\
    ring_unit r (ring_matrix_det r (m2:A^N^N))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_unit; RING_MATRIX_DET] THEN
    ASM_MESON_TAC[RING_MATRIX_DET; RING_MUL_SYM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`general_linear_group r:(A^N^N)group`;
                   `m1:A^N^N`; `m2:A^N^N`] GROUP_LINV_EQ) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MUL_LINV]]);;

let IN_GENERAL_LINEAR_GROUP_INVERTIBLE = prove
 (`!r (m:A^N^N).
        m IN group_carrier(general_linear_group r) <=>
        ring_matrix r m /\
        ?m'. ring_matrix r m' /\ ring_matrix_mul r m m' = ring_matrix_1 r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
  ASM_CASES_TAC `ring_matrix r (m:A^N^N)` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `ring_matrix_inv r (m:A^N^N)` THEN
    ASM_SIMP_TAC[RING_MATRIX_INV; RING_MATRIX_MUL_RINV];
    ASM_MESON_TAC[RING_MATRIX_MUL_EQ_1]]);;

let RING_MATRIX_INV_INV = prove
 (`!r (m:A^N^N).
        ring_matrix r m /\ ring_unit r (ring_matrix_det r m)
        ==> ring_matrix_inv r (ring_matrix_inv r m) = m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_matrix_inv r (m:A^N^N)`; `m:A^N^N`]
                RING_MATRIX_MUL_EQ_1) THEN
  ASM_SIMP_TAC[RING_MATRIX_INV; RING_MATRIX_MUL_LINV] THEN MESON_TAC[]);;

(* There is no hypothesis on the determinants: if one of them is not a unit, *)
(* both sides are the zero matrix.                                           *)
let RING_MATRIX_INV_MUL = prove
 (`!r (m1:A^N^N) m2.
        ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_inv r (ring_matrix_mul r m1 m2) =
            ring_matrix_mul r (ring_matrix_inv r m2) (ring_matrix_inv r m1)`,
  let lemma = prove
   (`!r (m:A^N^N).
        ~ring_unit r (ring_matrix_det r m)
        ==> ring_matrix_inv r m = ring_matrix_0 r`,
    SIMP_TAC[CART_EQ; RING_MATRIX_INV_COMPONENT; RING_MATRIX_0_COMPONENT;
             ring_inv; RING_MUL_LZERO; RING_COFACTOR]) in
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `ring_unit r (ring_matrix_det r (m1:A^N^N)) /\
    ring_unit r (ring_matrix_det r (m2:A^N^N))`
  THENL
   [MP_TAC(ISPECL [`general_linear_group r:(A^N^N)group`;
                   `m1:A^N^N`; `m2:A^N^N`] GROUP_INV_MUL) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    SUBGOAL_THEN
     `~ring_unit r (ring_matrix_det r (ring_matrix_mul r (m1:A^N^N) m2))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_UNIT_MUL_EQ; RING_MATRIX_DET];
      ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o GEN_REWRITE_RULE I [DE_MORGAN_THM]) THEN
    ASM_SIMP_TAC[lemma; RING_MATRIX_MUL_LZERO; RING_MATRIX_MUL_RZERO;
                 RING_MATRIX_INV]]);;

let GENERAL_LINEAR_GROUP_POW = prove
 (`!r (m:A^N^N) n.
        group_pow (general_linear_group r) m n = ring_matrix_pow r m n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; ring_matrix_pow; GENERAL_LINEAR_GROUP]);;

let FINITE_GENERAL_LINEAR_GROUP = prove
 (`!r:A ring.
        FINITE(ring_carrier r)
        ==> FINITE(group_carrier(general_linear_group r:(A^N^N)group))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {v:A^N | !k. 1 <= k /\ k <= dimindex(:N)
                        ==> (\k:num x:A. x IN ring_carrier r) k (v$k)}`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_CART THEN
    ASM_REWRITE_TAC[SET_RULE `{x:A | x IN s} = s`];
    REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `FINITE {m:A^N^N | !i. 1 <= i /\ i <= dimindex(:N)
                         ==> (\i:num v:A^N.
                                !k. 1 <= k /\ k <= dimindex(:N)
                                    ==> v$k IN ring_carrier r) i (m$i)}`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_CART THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[]] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; ring_matrix; SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The special linear group SL_N(r), and the determinant as a homomorphism   *)
(* from GL_N(r) to the unit group of r with kernel SL_N(r), which is         *)
(* therefore a normal subgroup.                                              *)
(* ------------------------------------------------------------------------- *)

let special_linear_group = new_definition
 `(special_linear_group (r:A ring)):(A^N^N)group =
        subgroup_generated (general_linear_group r)
          {m | ring_matrix r m /\ ring_matrix_det r m = ring_1 r}`;;

let SPECIAL_LINEAR_SUBGROUP_OF_GENERAL_LINEAR_GROUP = prove
 (`!r:A ring.
        {m:A^N^N | ring_matrix r m /\ ring_matrix_det r m = ring_1 r}
        subgroup_of general_linear_group r`,
  GEN_TAC THEN
  REWRITE_TAC[subgroup_of; GENERAL_LINEAR_GROUP; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[RING_UNIT_1; RING_MATRIX_1; RING_MATRIX_DET_1; RING_MATRIX_INV;
           RING_MATRIX_MUL] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_DET_INV; RING_UNIT_1; RING_INV_1];
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MUL_LID; RING_1]]);;

let SPECIAL_LINEAR_GROUP = prove
 (`(!r:A ring. group_carrier(special_linear_group r:(A^N^N)group) =
               {m | ring_matrix r m /\ ring_matrix_det r m = ring_1 r}) /\
   (!r:A ring. group_id(special_linear_group r:(A^N^N)group) =
               ring_matrix_1 r) /\
   (!r:A ring. group_inv(special_linear_group r:(A^N^N)group) =
               ring_matrix_inv r) /\
   (!r:A ring. group_mul(special_linear_group r:(A^N^N)group) =
               ring_matrix_mul r)`,
  REWRITE_TAC[special_linear_group] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
           SPECIAL_LINEAR_SUBGROUP_OF_GENERAL_LINEAR_GROUP] THEN
  REWRITE_TAC[SUBGROUP_GENERATED; GENERAL_LINEAR_GROUP]);;

let IN_SPECIAL_LINEAR_GROUP = prove
 (`!(r:A ring) (m:A^N^N).
        m IN group_carrier(special_linear_group r) <=>
        ring_matrix r m /\ ring_matrix_det r m = ring_1 r`,
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM]);;

let RING_MATRIX_SPECIAL_LINEAR_GROUP = prove
 (`!(r:A ring) (m:A^N^N).
        m IN group_carrier(special_linear_group r) ==> ring_matrix r m`,
  SIMP_TAC[IN_SPECIAL_LINEAR_GROUP]);;

let IN_SPECIAL_LINEAR_GROUP_MUL = prove
 (`!(r:A ring) (m1:A^N^N) m2.
        m1 IN group_carrier(special_linear_group r) /\
        m2 IN group_carrier(special_linear_group r)
        ==> ring_matrix_mul r m1 m2 IN group_carrier(special_linear_group r)`,
  MESON_TAC[GROUP_MUL; SPECIAL_LINEAR_GROUP]);;

let IN_SPECIAL_LINEAR_GROUP_1 = prove
 (`!r:A ring.
        ring_matrix_1 r:A^N^N IN group_carrier(special_linear_group r)`,
  MESON_TAC[GROUP_ID; SPECIAL_LINEAR_GROUP]);;

let SPECIAL_LINEAR_GROUP_POW = prove
 (`!r (m:A^N^N) n.
        group_pow (special_linear_group r) m n = ring_matrix_pow r m n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; ring_matrix_pow; SPECIAL_LINEAR_GROUP]);;

let SUBGROUP_OF_SPECIAL_LINEAR_GROUP = prove
 (`!r (E:(A^N^N)->bool).
        E subgroup_of special_linear_group r <=>
        (!x. x IN E ==> ring_matrix r x /\ ring_matrix_det r x = ring_1 r) /\
        ring_matrix_1 r IN E /\
        (!x. x IN E ==> ring_matrix_inv r x IN E) /\
        (!x y. x IN E /\ y IN E ==> ring_matrix_mul r x y IN E)`,
  REWRITE_TAC[subgroup_of; SPECIAL_LINEAR_GROUP; SUBSET; IN_ELIM_THM]);;

let GROUP_HOMOMORPHISM_RING_MATRIX_DET = prove
 (`!r:A ring.
        group_homomorphism
         (general_linear_group r:(A^N^N)group,unit_group r)
         (ring_matrix_det r)`,
  SIMP_TAC[GROUP_HOMOMORPHISM; GENERAL_LINEAR_GROUP; UNIT_GROUP; SUBSET;
           FORALL_IN_IMAGE; IN_ELIM_THM; RING_MATRIX_DET_MUL]);;

let GROUP_KERNEL_RING_MATRIX_DET = prove
 (`!r:A ring.
        group_kernel (general_linear_group r:(A^N^N)group,unit_group r)
                     (ring_matrix_det r) =
        group_carrier(special_linear_group r)`,
  REWRITE_TAC[group_kernel; GENERAL_LINEAR_GROUP; SPECIAL_LINEAR_GROUP;
              UNIT_GROUP; EXTENSION; IN_ELIM_THM] THEN
  MESON_TAC[RING_UNIT_1]);;

let SPECIAL_LINEAR_NORMAL_SUBGROUP_OF_GENERAL_LINEAR_GROUP = prove
 (`!r:A ring.
        group_carrier(special_linear_group r:(A^N^N)group)
        normal_subgroup_of general_linear_group r`,
  GEN_TAC THEN REWRITE_TAC[GSYM GROUP_KERNEL_RING_MATRIX_DET] THEN
  MATCH_MP_TAC NORMAL_SUBGROUP_GROUP_KERNEL THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_RING_MATRIX_DET]);;

(* ------------------------------------------------------------------------- *)
(* Entrywise images of matrices: ring_matrix_map f m applies f to every      *)
(* entry. For a ring homomorphism f it commutes with the operations and with *)
(* the determinant, so it induces homomorphisms of GL_N and SL_N, which are  *)
(* injective if f is.                                                        *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_map = new_definition
 `(ring_matrix_map (f:A->B) (m:A^N^M)):B^N^M = lambda i j. f(m$i$j)`;;

let RING_MATRIX_MAP_COMPONENT = prove
 (`!(f:A->B) (m:A^N^M) i j. (ring_matrix_map f m)$i$j = f(m$i$j)`,
  REPEAT GEN_TAC THEN MAP_EVERY INDEX_INRANGE_TAC [`i:num`; `j:num`] THEN
  ASM_SIMP_TAC[ring_matrix_map; LAMBDA_BETA]);;

let RING_MATRIX_MAP = prove
 (`!r r' (f:A->B) (m:A^N^M).
        ring_homomorphism(r,r') f /\ ring_matrix r m
        ==> ring_matrix r' (ring_matrix_map f m)`,
  REWRITE_TAC[ring_matrix; ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT]);;

let RING_MATRIX_MAP_RING_MATRIX = prove
 (`!(a:A ring) (b:B ring) f (m:A^N^M).
        ring_matrix a m /\ (!x. x IN ring_carrier a ==> f x IN ring_carrier b)
        ==> ring_matrix b (ring_matrix_map f m)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_MAP_COMPONENT]);;

let RING_MATRIX_MAP_ID = prove
 (`!m:A^N^M. ring_matrix_map (\x. x) m = m`,
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA]);;

let RING_MATRIX_MAP_COMPOSE = prove
 (`!(f:A->B) (g:B->C) (m:A^N^M).
        ring_matrix_map g (ring_matrix_map f m) = ring_matrix_map (g o f) m`,
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA; o_THM]);;

let RING_MATRIX_MAP_EQ = prove
 (`!(r:A ring) (f:A->B) g (m:A^N^M).
        ring_matrix r m /\ (!x. x IN ring_carrier r ==> f x = g x)
        ==> ring_matrix_map f m = ring_matrix_map g m`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let RING_MATRIX_MAP_MAP_COMPATIBLE = prove
 (`!(a:A ring) (pa:A->K) (pb:B->K) (f:A->B) (m:A^N^M).
        ring_matrix a m /\ (!x. x IN ring_carrier a ==> pb(f x) = pa x)
        ==> ring_matrix_map pb (ring_matrix_map f m) = ring_matrix_map pa m`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN ASM_SIMP_TAC[]);;

let RING_MATRIX_MAP_INJECTIVE_EQ = prove
 (`!r (f:A->B) (m1:A^N^M) m2.
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r /\ f x = f y
               ==> x = y) /\
        ring_matrix r m1 /\ ring_matrix r m2
        ==> (ring_matrix_map f m1 = ring_matrix_map f m2 <=> m1 = m2)`,
  REWRITE_TAC[RING_MATRIX_COMPONENTS; CART_EQ_FULL;
              RING_MATRIX_MAP_COMPONENT] THEN
  MESON_TAC[]);;

let RING_MATRIX_MAP_INJECTIVE = prove
 (`!r r' (f:A->B) (m1:A^N^M) m2.
        ring_monomorphism(r,r') f /\ ring_matrix r m1 /\ ring_matrix r m2 /\
        ring_matrix_map f m1 = ring_matrix_map f m2
        ==> m1 = m2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `f:A->B`; `m1:A^N^M`; `m2:A^N^M`]
        RING_MATRIX_MAP_INJECTIVE_EQ) THEN
  ASM_REWRITE_TAC[]);;

let RING_MATRIX_MAP_MUL = prove
 (`!r r' (f:A->B) (m1:A^N^M) (m2:A^P^N).
        ring_homomorphism(r,r') f /\ ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_map f (ring_matrix_mul r m1 m2) =
            ring_matrix_mul r' (ring_matrix_map f m1) (ring_matrix_map f m2)`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; RING_MATRIX_MUL_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM th) o
      lhand o snd)) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN ASM_SIMP_TAC[]);;

let RING_MATRIX_MAP_1 = prove
 (`!r r' (f:A->B).
        ring_homomorphism(r,r') f
        ==> ring_matrix_map f (ring_matrix_1 r:A^N^N) = ring_matrix_1 r'`,
  REWRITE_TAC[ring_homomorphism] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; RING_MATRIX_1_COMPONENT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let RING_MATRIX_MAP_0 = prove
 (`!r r' (f:A->B).
        ring_homomorphism(r,r') f
        ==> ring_matrix_map f (ring_matrix_0 r:A^N^M) = ring_matrix_0 r'`,
  REWRITE_TAC[ring_homomorphism] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; RING_MATRIX_0_COMPONENT] THEN
  ASM_REWRITE_TAC[]);;

let RING_MATRIX_MAP_NEG = prove
 (`!r r' (f:A->B) (m:A^N^M).
        ring_homomorphism(r,r') f /\ ring_matrix r m
        ==> ring_matrix_map f (ring_matrix_neg r m) =
            ring_matrix_neg r' (ring_matrix_map f m)`,
  REWRITE_TAC[ring_matrix; ring_homomorphism] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; RING_MATRIX_NEG_COMPONENT] THEN
  ASM_SIMP_TAC[]);;

let RING_MATRIX_MAP_ADD = prove
 (`!r r' (f:A->B) (m1:A^N^M) m2.
        ring_homomorphism(r,r') f /\ ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_map f (ring_matrix_add r m1 m2) =
            ring_matrix_add r' (ring_matrix_map f m1) (ring_matrix_map f m2)`,
  REWRITE_TAC[ring_matrix; ring_homomorphism] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; RING_MATRIX_ADD_COMPONENT] THEN
  ASM_SIMP_TAC[]);;

let RING_MATRIX_MAP_SUB = prove
 (`!r r' (f:A->B) (m1:A^N^M) m2.
        ring_homomorphism(r,r') f /\ ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_map f (ring_matrix_sub r m1 m2) =
            ring_matrix_sub r' (ring_matrix_map f m1) (ring_matrix_map f m2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_MATRIX_SUB_ADD_NEG] THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_ADD; RING_MATRIX_MAP_NEG; RING_MATRIX_NEG]);;

let RING_MATRIX_MAP_CMUL = prove
 (`!r r' (f:A->B) c (m:A^N^M).
        ring_homomorphism(r,r') f /\ c IN ring_carrier r /\ ring_matrix r m
        ==> ring_matrix_map f (ring_matrix_cmul r c m) =
            ring_matrix_cmul r' (f c) (ring_matrix_map f m)`,
  REWRITE_TAC[ring_matrix; ring_homomorphism] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; RING_MATRIX_CMUL_COMPONENT] THEN
  ASM_SIMP_TAC[]);;

let RING_MATRIX_MAP_TRANSP = prove
 (`!(f:A->B) (m:A^N^M).
        ring_matrix_map f (ring_matrix_transp m) =
        ring_matrix_transp(ring_matrix_map f m)`,
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; RING_MATRIX_TRANSP_COMPONENT]);;

let RING_MATRIX_MAP_POW = prove
 (`!r r' (f:A->B) (m:A^N^N) n.
        ring_homomorphism(r,r') f /\ ring_matrix r m
        ==> ring_matrix_map f (ring_matrix_pow r m n) =
            ring_matrix_pow r' (ring_matrix_map f m) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_matrix_pow; RING_MATRIX_MAP_1; RING_MATRIX_MAP_MUL;
               RING_MATRIX_POW]);;

let RING_MATRIX_DET_MAP = prove
 (`!r r' (f:A->B) (m:A^N^N).
        ring_homomorphism(r,r') f /\ ring_matrix r m
        ==> ring_matrix_det r' (ring_matrix_map f m) = f(ring_matrix_det r m)`,
  REWRITE_TAC[ring_matrix; ring_matrix_det] THEN REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_HOMOMORPHISM o rand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_DET_EQ THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT]);;

let RING_MATRIX_DET_IN_SUBRING = prove
 (`!(r:A ring) (s:A->bool) (m:A^N^N).
     s subring_of r /\
     (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
            ==> m$i$j IN s)
     ==> ring_matrix_det r m IN s`,
  REWRITE_TAC[ring_matrix_det] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_DET_SUBRING THEN ASM_SIMP_TAC[IN_NUMSEG]);;

let GROUP_HOMOMORPHISM_RING_MATRIX_MAP = prove
 (`!r r' (f:A->B).
        ring_homomorphism(r,r') f
        ==> group_homomorphism
             (general_linear_group r:(A^N^N)group,general_linear_group r')
             (ring_matrix_map f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; GENERAL_LINEAR_GROUP; SUBSET;
              FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[RING_MATRIX_MAP];
    ASM_SIMP_TAC[RING_MATRIX_DET_MAP] THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[RING_MATRIX_MAP_MUL]]);;

let GROUP_HOMOMORPHISM_RING_MATRIX_MAP_SPECIAL = prove
 (`!r r' (f:A->B).
        ring_homomorphism(r,r') f
        ==> group_homomorphism
             (special_linear_group r:(A^N^N)group,special_linear_group r')
             (ring_matrix_map f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SPECIAL_LINEAR_GROUP; SUBSET;
              FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[RING_MATRIX_MAP];
    ASM_SIMP_TAC[RING_MATRIX_DET_MAP] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_MATRIX_MAP_MUL]]);;

let GROUP_MONOMORPHISM_RING_MATRIX_MAP = prove
 (`!r r' (f:A->B).
        ring_monomorphism(r,r') f
        ==> group_monomorphism
             (general_linear_group r:(A^N^N)group,general_linear_group r')
             (ring_matrix_map f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_monomorphism] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ring_monomorphism]) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_MATRIX_MAP] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  ASM_MESON_TAC[RING_MATRIX_MAP_INJECTIVE]);;

let GROUP_MONOMORPHISM_RING_MATRIX_MAP_SPECIAL = prove
 (`!r r' (f:A->B).
        ring_monomorphism(r,r') f
        ==> group_monomorphism
             (special_linear_group r:(A^N^N)group,special_linear_group r')
             (ring_matrix_map f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_monomorphism] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ring_monomorphism]) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_MATRIX_MAP_SPECIAL] THEN
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP] THEN
  ASM_MESON_TAC[RING_MATRIX_MAP_INJECTIVE]);;

let GROUP_ISOMORPHISMS_RING_MATRIX_MAP = prove
 (`!(r:A ring) (r':B ring) f g.
        ring_isomorphisms (r,r') (f,g)
        ==> group_isomorphisms
             (general_linear_group r:(A^N^N)group,general_linear_group r')
             (ring_matrix_map f,ring_matrix_map g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_isomorphisms; group_isomorphisms] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_MATRIX_MAP] THEN
  CONJ_TAC THEN GEN_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
  STRIP_TAC THEN SIMP_TAC[ring_matrix_map; CART_EQ; LAMBDA_BETA] THEN
  ASM_SIMP_TAC[]);;

let ISOMORPHIC_GENERAL_LINEAR_GROUPS = prove
 (`!(r:A ring) (r':B ring).
        r isomorphic_ring r'
        ==> (general_linear_group r:(A^N^N)group) isomorphic_group
            (general_linear_group r':(B^N^N)group)`,
  REWRITE_TAC[isomorphic_ring; isomorphic_group; ring_isomorphism;
              group_isomorphism] THEN
  MESON_TAC[GROUP_ISOMORPHISMS_RING_MATRIX_MAP]);;

let GROUP_ISOMORPHISMS_RING_MATRIX_MAP_SPECIAL = prove
 (`!(r:A ring) (r':B ring) f g.
        ring_isomorphisms (r,r') (f,g)
        ==> group_isomorphisms
             (special_linear_group r:(A^N^N)group,special_linear_group r')
             (ring_matrix_map f,ring_matrix_map g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_isomorphisms; group_isomorphisms] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_MATRIX_MAP_SPECIAL] THEN
  ASM_SIMP_TAC[IN_SPECIAL_LINEAR_GROUP; RING_MATRIX_COMPONENTS; CART_EQ_FULL;
               RING_MATRIX_MAP_COMPONENT]);;

let ISOMORPHIC_SPECIAL_LINEAR_GROUPS = prove
 (`!(r:A ring) (r':B ring).
        r isomorphic_ring r'
        ==> (special_linear_group r:(A^N^N)group) isomorphic_group
            (special_linear_group r':(B^N^N)group)`,
  REWRITE_TAC[isomorphic_ring; isomorphic_group; ring_isomorphism;
              group_isomorphism] THEN
  MESON_TAC[GROUP_ISOMORPHISMS_RING_MATRIX_MAP_SPECIAL]);;

let RING_MATRIX_MAP_INV = prove
 (`!(R:B ring) (K:C ring) (h:B->C) (m:B^N^N).
        ring_homomorphism(R,K) h /\ m IN group_carrier(general_linear_group R)
        ==> ring_matrix_map h (ring_matrix_inv R m) =
            ring_matrix_inv K (ring_matrix_map h m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:B^N^N` o MATCH_MP GROUP_HOMOMORPHISM_INV o
    MATCH_MP GROUP_HOMOMORPHISM_RING_MATRIX_MAP) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

(* Lifting along a surjective ring homomorphism f that reflects units: every *)
(* element of GL_N(r') is the image of an element of GL_N(r).                *)
let RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_LIFT = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (m:B^N^N).
        ring_homomorphism(r,r') f /\
        IMAGE f (ring_carrier r) = ring_carrier r' /\
        (!x. x IN ring_carrier r /\ ring_unit r' (f x) ==> ring_unit r x) /\
        m IN group_carrier(general_linear_group r')
        ==> ?g. g IN group_carrier(general_linear_group r) /\
                ring_matrix_map f g = m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?h. !y. y IN ring_carrier r'
            ==> h y IN ring_carrier r /\ (f:A->B)(h y) = y`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_matrix_map (h:B->A) (m:B^N^N)` THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ring_matrix]) THEN
  SUBGOAL_THEN
   `ring_matrix r (ring_matrix_map (h:B->A) (m:B^N^N)) /\
    ring_matrix_map (f:A->B) (ring_matrix_map h m) = m`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ring_matrix; CART_EQ; RING_MATRIX_MAP_COMPONENT];
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[RING_MATRIX_DET] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`;
                 `ring_matrix_map (h:B->A) (m:B^N^N)`]
        RING_MATRIX_DET_MAP) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 2 x 2 matrices: ring_mat2 a b c d is the matrix with first row a b and    *)
(* second row c d, that is, vector[vector[a;b]; vector[c;d]]                 *)
(* (RING_MAT2_VECTOR). The formulas for products, the identity, the          *)
(* determinant and the inverse, and the conditions for ring_mat2 a b c d to  *)
(* be in GL_2(r) and in SL_2(r).                                             *)
(* ------------------------------------------------------------------------- *)

let FORALL_2 = prove
 (`!P. (!i. 1 <= i /\ i <= 2 ==> P i) <=> P 1 /\ P 2`,
  MESON_TAC[ARITH_RULE `1 <= i /\ i <= 2 <=> i = 1 \/ i = 2`;
            ARITH_RULE `1 <= 1 /\ 1 <= 2 /\ 2 <= 2`]);;

let FORALL_2_2 = prove
 (`!P. (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> P i j) <=>
       P 1 1 /\ P 1 2 /\ P 2 1 /\ P 2 2`,
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> p <=> (a /\ b ==> c /\ d ==> p)`;
              RIGHT_FORALL_IMP_THM; FORALL_2; GSYM CONJ_ASSOC]);;

let RING_MATRIX_MUL_2 = prove
 (`!(k:A ring) (m:A^2^2) (n:A^2^2).
        ring_matrix k m /\ ring_matrix k n
        ==> (ring_matrix_mul k m n)$1$1 =
            ring_add k (ring_mul k (m$1$1) (n$1$1))
              (ring_mul k (m$1$2) (n$2$1)) /\
            (ring_matrix_mul k m n)$1$2 =
            ring_add k (ring_mul k (m$1$1) (n$1$2))
              (ring_mul k (m$1$2) (n$2$2)) /\
            (ring_matrix_mul k m n)$2$1 =
            ring_add k (ring_mul k (m$2$1) (n$1$1))
              (ring_mul k (m$2$2) (n$2$1)) /\
            (ring_matrix_mul k m n)$2$2 =
            ring_add k (ring_mul k (m$2$1) (n$1$2))
              (ring_mul k (m$2$2) (n$2$2))`,
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_2_2] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[RING_MATRIX_MUL_COMPONENT; DIMINDEX_2] THEN
  ASM_SIMP_TAC[RING_SUM_NUMSEG_2; RING_MUL]);;

let ring_mat2 = new_definition
 `(ring_mat2:A->A->A->A->A^2^2) a b c d =
        lambda i j. if i = 1 then (if j = 1 then a else b)
                    else (if j = 1 then c else d)`;;

let RING_MAT2_COMPONENT = prove
 (`!a b c d:A.
        (ring_mat2 a b c d)$1$1 = a /\ (ring_mat2 a b c d)$1$2 = b /\
        (ring_mat2 a b c d)$2$1 = c /\ (ring_mat2 a b c d)$2$2 = d`,
  SIMP_TAC[ring_mat2; LAMBDA_BETA; DIMINDEX_2; ARITH]);;

let RING_MAT2_VECTOR = prove
 (`!a b c d:A. ring_mat2 a b c d = vector[vector[a;b]; vector[c;d]]`,
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; RING_MAT2_COMPONENT; vector;
           LAMBDA_BETA; EL_CONS; ARITH]);;

let RING_MAT2_EXPAND = prove
 (`!m:A^2^2. m = ring_mat2 (m$1$1) (m$1$2) (m$2$1) (m$2$2)`,
  GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT]);;

let RING_MAT2_EQ = prove
 (`!a b c d a' b' c' d':A.
        ring_mat2 a b c d = ring_mat2 a' b' c' d' <=>
        a = a' /\ b = b' /\ c = c' /\ d = d'`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; RING_MAT2_COMPONENT] THEN
  CONV_TAC TAUT);;

let FORALL_RING_MAT2 = prove
 (`!P. (!m:A^2^2. P m) <=> (!a b c d. P(ring_mat2 a b c d))`,
  MESON_TAC[RING_MAT2_EXPAND]);;

let EXISTS_RING_MAT2 = prove
 (`!P. (?m:A^2^2. P m) <=> (?a b c d. P(ring_mat2 a b c d))`,
  MESON_TAC[RING_MAT2_EXPAND]);;

(* Counting 2 x 2 matrices row by row: if the first row (a,b) can be chosen  *)
(* in m ways, and for each of them the second row (c,d) in n ways, the set   *)
(* has m * n elements.                                                       *)
let HAS_SIZE_MAT2_DEPENDENT = prove
 (`!(s:A^2^2->bool) P Q m n.
        (!a b c d. ring_mat2 a b c d IN s <=> P a b /\ Q a b c d) /\
        {(a,b) | P a b} HAS_SIZE m /\
        (!a b. P a b ==> {(c,d) | Q a b c d} HAS_SIZE n)
        ==> s HAS_SIZE (m * n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `s = IMAGE (\p:(A#A)#(A#A). ring_mat2 (FST(FST p)) (SND(FST p))
                                         (FST(SND p)) (SND(SND p)))
              {(x,y) | x IN {(a,b) | P a b} /\
                       y IN {(c,d) | Q (FST x) (SND x) c d}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_EQ; FST; SND] THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN CONJ_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; RING_MAT2_EQ; PAIR_EQ] THEN SMT_TAC[];
      MATCH_MP_TAC HAS_SIZE_PRODUCT_DEPENDENT THEN
      ASM_SIMP_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM]]]);;

let RING_MATRIX_MAT2 = prove
 (`!r a b c d:A.
        ring_matrix r (ring_mat2 a b c d) <=>
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r`,
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_2_2; RING_MAT2_COMPONENT]);;

let RING_MATRIX_1_MAT2 = prove
 (`!r:A ring. ring_matrix_1 r:A^2^2 = ring_mat2 (ring_1 r) (ring_0 r)
                                                (ring_0 r) (ring_1 r)`,
  GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
  SIMP_TAC[RING_MATRIX_1_COMPONENT; RING_MAT2_COMPONENT; DIMINDEX_2; ARITH]);;

let RING_MATRIX_MUL_MAT2 = prove
 (`!r a b c d a' b' c' d':A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        a' IN ring_carrier r /\ b' IN ring_carrier r /\
        c' IN ring_carrier r /\ d' IN ring_carrier r
        ==> ring_matrix_mul r (ring_mat2 a b c d) (ring_mat2 a' b' c' d') =
            ring_mat2 (ring_add r (ring_mul r a a') (ring_mul r b c'))
                      (ring_add r (ring_mul r a b') (ring_mul r b d'))
                      (ring_add r (ring_mul r c a') (ring_mul r d c'))
                      (ring_add r (ring_mul r c b') (ring_mul r d d'))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
  SIMP_TAC[RING_MATRIX_MUL_COMPONENT; DIMINDEX_2] THEN
  ASM_SIMP_TAC[RING_SUM_NUMSEG_2; RING_MAT2_COMPONENT; RING_MUL]);;

let RING_MATRIX_DET_MAT2 = prove
 (`!r a b c d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_det r (ring_mat2 a b c d) =
            ring_sub r (ring_mul r a d) (ring_mul r b c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
  ASM_SIMP_TAC[RING_DET_NUMSEG_2; RING_MAT2_COMPONENT]);;

let RING_MATRIX_INV_MAT2 = prove
 (`!r a b c d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_inv r (ring_mat2 a b c d) =
            ring_mat2
             (ring_mul r (ring_inv r (ring_sub r (ring_mul r a d)
                                                 (ring_mul r b c))) d)
             (ring_mul r (ring_inv r (ring_sub r (ring_mul r a d)
                                                 (ring_mul r b c)))
                         (ring_neg r b))
             (ring_mul r (ring_inv r (ring_sub r (ring_mul r a d)
                                                 (ring_mul r b c)))
                         (ring_neg r c))
             (ring_mul r (ring_inv r (ring_sub r (ring_mul r a d)
                                                 (ring_mul r b c))) a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
  SIMP_TAC[RING_MATRIX_INV_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[ring_cofactor] THEN
  ASM_SIMP_TAC[RING_DET_NUMSEG_2; ARITH_EQ; RING_1; RING_0;
               RING_MAT2_COMPONENT] THEN
  REPEAT CONJ_TAC THEN AP_TERM_TAC THEN RING_TAC);;

let RING_MATRIX_INV_MAT2_DET_1 = prove
 (`!r a b c d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        ring_sub r (ring_mul r a d) (ring_mul r b c) = ring_1 r
        ==> ring_matrix_inv r (ring_mat2 a b c d) =
            ring_mat2 d (ring_neg r b) (ring_neg r c) a`,
  SIMP_TAC[RING_MATRIX_INV_MAT2; RING_INV_1; RING_MUL_LID; RING_NEG]);;

let RING_MATRIX_INV_MAT2_DIAGONAL = prove
 (`!(r:A ring) a b.
        ring_unit r a /\ ring_unit r b
        ==> ring_matrix_inv r (ring_mat2 a (ring_0 r) (ring_0 r) b) =
            ring_mat2 (ring_inv r a) (ring_0 r) (ring_0 r) (ring_inv r b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier r /\ b IN ring_carrier r /\
    ring_inv r a IN ring_carrier r /\ ring_inv r b IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_mat2 a (ring_0 r) (ring_0 r) b:A^2^2`;
    `ring_mat2 (ring_inv r a) (ring_0 r) (ring_0 r) (ring_inv r b):A^2^2`]
   RING_MATRIX_MUL_EQ_1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_MATRIX_MUL_MAT2; RING_MATRIX_1_MAT2;
                 RING_0; RING_1; RING_MUL_RINV; RING_MUL_LZERO; RING_MUL_RZERO;
                 RING_ADD_LZERO; RING_ADD_RZERO];
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let RING_MATRIX_MAP_MAT2 = prove
 (`!(f:A->B) a b c d.
        ring_matrix_map f (ring_mat2 a b c d) =
        ring_mat2 (f a) (f b) (f c) (f d)`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; RING_MAT2_COMPONENT; DIMINDEX_2]);;

let RING_MATRIX_MAP_MAT2_EXPAND = prove
 (`!(f:A->B) (g:A^2^2).
        ring_matrix_map f g =
        ring_mat2 (f(g$1$1)) (f(g$1$2)) (f(g$2$1)) (f(g$2$2))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2]);;

let IN_GENERAL_LINEAR_GROUP_MAT2 = prove
 (`!r a b c d:A.
        ring_mat2 a b c d IN group_carrier(general_linear_group r) <=>
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        ring_unit r (ring_sub r (ring_mul r a d) (ring_mul r b c))`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
  SMT_TAC[RING_MATRIX_DET_MAT2]);;

let IN_SPECIAL_LINEAR_GROUP_MAT2 = prove
 (`!r a b c d:A.
        ring_mat2 a b c d IN group_carrier(special_linear_group r) <=>
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        ring_sub r (ring_mul r a d) (ring_mul r b c) = ring_1 r`,
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
  SMT_TAC[RING_MATRIX_DET_MAT2]);;

let GENERAL_LINEAR_GROUP_EXISTS_BOTTOM_ROW_2 = prove
 (`!(k:A ring) (p:A) (q:A).
    field k /\ p IN ring_carrier k /\ q IN ring_carrier k /\
    ~(p = ring_0 k /\ q = ring_0 k)
    ==> ?g:A^2^2. g IN group_carrier(general_linear_group k) /\
                  g$2$1 = p /\ g$2$2 = q`,
  (REPEAT STRIP_TAC THEN ASM_CASES_TAC `q:A = ring_0 k` THENL
   [EXISTS_TAC `ring_mat2 (ring_0 k) (ring_1 k) (p:A) (q:A)` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO; RING_MUL_LID;
                 RING_SUB_LZERO; RING_UNIT_NEG; RING_NEG; RING_NEG_EQ_0;
                 FIELD_UNIT] THEN
    ASM_MESON_TAC[];
    EXISTS_TAC `ring_mat2 (ring_1 k) (ring_0 k) (p:A) (q:A)` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO; RING_MUL_LID;
                 RING_SUB_RZERO; FIELD_UNIT]]));;

let RING_MAT2_DIAGONAL_POW = prove
 (`!r a d:A n.
        a IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_pow r (ring_mat2 a (ring_0 r) (ring_0 r) d) n =
            ring_mat2 (ring_pow r a n) (ring_0 r) (ring_0 r) (ring_pow r d n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[ring_matrix_pow; ring_pow; RING_MATRIX_1_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_POW; RING_MAT2_EQ;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
               RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Trace and characteristic polynomial: ring_matrix_trace r m is the sum of  *)
(* the diagonal entries, and ring_matrix_charpoly r m is ring_charpoly of    *)
(* Library/ring_det.ml on the indices 1..N, a polynomial in one variable.    *)
(* The trace is linear, tr(m1 m2) = tr(m2 m1), and trace, determinant and    *)
(* characteristic polynomial are unchanged by conjugation with an element of *)
(* GL_N(r). For 2 x 2 matrices the characteristic polynomial is determined   *)
(* by the trace and the determinant.                                         *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_trace = new_definition
 `ring_matrix_trace (a:A ring) (m:A^N^N) =
        ring_sum a (1..dimindex(:N)) (\i. m$i$i)`;;

let ring_matrix_charpoly = new_definition
 `ring_matrix_charpoly (a:A ring) (m:A^N^N) =
        ring_charpoly a (1..dimindex(:N)) (\i j. m$i$j)`;;

let RING_MATRIX_TRACE = prove
 (`!(a:A ring) (m:A^N^N). ring_matrix_trace a m IN ring_carrier a`,
  REWRITE_TAC[ring_matrix_trace; RING_SUM]);;

let RING_MATRIX_CHARPOLY = prove
 (`!(a:A ring) (m:A^N^N).
        ring_matrix_charpoly a m IN ring_carrier(poly_ring a (:1))`,
  REWRITE_TAC[ring_matrix_charpoly; RING_CHARPOLY]);;

let RING_MATRIX_TRACE_0 = prove
 (`!r:A ring. ring_matrix_trace r (ring_matrix_0 r:A^N^N) = ring_0 r`,
  GEN_TAC THEN REWRITE_TAC[ring_matrix_trace] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN
  SIMP_TAC[RING_MATRIX_0_COMPONENT]);;

let RING_MATRIX_TRACE_NEG = prove
 (`!r (m:A^N^N).
        ring_matrix r m
        ==> ring_matrix_trace r (ring_matrix_neg r m) =
            ring_neg r (ring_matrix_trace r m)`,
  SIMP_TAC[ring_matrix; ring_matrix_trace; RING_MATRIX_NEG_COMPONENT;
           RING_SUM_NEG; FINITE_NUMSEG; IN_NUMSEG]);;

let RING_MATRIX_TRACE_ADD = prove
 (`!r (m1:A^N^N) m2.
        ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_trace r (ring_matrix_add r m1 m2) =
            ring_add r (ring_matrix_trace r m1) (ring_matrix_trace r m2)`,
  SIMP_TAC[ring_matrix; ring_matrix_trace; RING_MATRIX_ADD_COMPONENT;
           RING_SUM_ADD; FINITE_NUMSEG; IN_NUMSEG]);;

let RING_MATRIX_TRACE_SUB = prove
 (`!r (m1:A^N^N) m2.
        ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_trace r (ring_matrix_sub r m1 m2) =
            ring_sub r (ring_matrix_trace r m1) (ring_matrix_trace r m2)`,
  SIMP_TAC[RING_MATRIX_SUB_ADD_NEG; RING_MATRIX_TRACE_ADD;
           RING_MATRIX_TRACE_NEG; RING_MATRIX_NEG; ring_sub]);;

let RING_MATRIX_TRACE_CMUL = prove
 (`!r c (m:A^N^N).
        c IN ring_carrier r /\ ring_matrix r m
        ==> ring_matrix_trace r (ring_matrix_cmul r c m) =
            ring_mul r c (ring_matrix_trace r m)`,
  SIMP_TAC[ring_matrix; ring_matrix_trace; RING_MATRIX_CMUL_COMPONENT;
           RING_SUM_LMUL; FINITE_NUMSEG; IN_NUMSEG]);;

let RING_MATRIX_TRACE_TRANSP = prove
 (`!r (m:A^N^N).
        ring_matrix_trace r (ring_matrix_transp m) = ring_matrix_trace r m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix_trace] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN
  SIMP_TAC[RING_MATRIX_TRANSP_COMPONENT]);;

let RING_MATRIX_TRACE_MUL_SYM = prove
 (`!r (m1:A^N^M) (m2:A^M^N).
        ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_trace r (ring_matrix_mul r m1 m2) =
            ring_matrix_trace r (ring_matrix_mul r m2 m1)`,
  REWRITE_TAC[ring_matrix; ring_matrix_trace; ring_matrix_mul] THEN
  REPEAT STRIP_TAC THEN RING_SUM_SIMP_TAC[LAMBDA_BETA] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o rand o snd) THEN
  ASM RING_SUM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM RING_SUM_SIMP_TAC[RING_MUL_SYM]);;

let RING_MATRIX_TRACE_MAP = prove
 (`!(a:A ring) (b:B ring) (f:A->B) (m:A^N^N).
        ring_homomorphism(a,b) f /\ ring_matrix a m
        ==> ring_matrix_trace b (ring_matrix_map f m) =
            f(ring_matrix_trace a m)`,
  REWRITE_TAC[ring_matrix; ring_matrix_trace] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM th) o
      rand o snd)) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; o_THM]);;

let RING_MATRIX_CHARPOLY_MAP = prove
 (`!(a:A ring) (b:B ring) (f:A->B) (m:A^N^N).
        ring_homomorphism(a,b) f /\ ring_matrix a m
        ==> ring_matrix_charpoly b (ring_matrix_map f m) =
            f o ring_matrix_charpoly a m`,
  REWRITE_TAC[ring_matrix; ring_matrix_charpoly] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`; `1..dimindex(:N)`;
                 `\i j. (m:A^N^N)$i$j`] RING_CHARPOLY_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_CHARPOLY_EQ THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT]);;

let RING_MATRIX_CHARPOLY_TRANSP = prove
 (`!r (m:A^N^N).
        ring_matrix_charpoly r (ring_matrix_transp m) =
        ring_matrix_charpoly r m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix_charpoly] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_CHARPOLY_TRANSP o rand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_CHARPOLY_EQ THEN
  SIMP_TAC[RING_MATRIX_TRANSP_COMPONENT]);;

let RING_MATRIX_TRACE_CHARPOLY = prove
 (`!(a:A ring) (m:A^N^N).
        ring_matrix a m
        ==> ring_matrix_trace a m =
            ring_neg a (coeff (dimindex(:N) - 1) (ring_matrix_charpoly a m))`,
  REWRITE_TAC[ring_matrix; ring_matrix_trace; ring_matrix_charpoly] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `1..dimindex(:N)`; `\i j. (m:A^N^N)$i$j`]
    RING_CHARPOLY_COEFF_TRACE) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; CARD_NUMSEG_1; NUMSEG_EMPTY; NOT_LT;
               DIMINDEX_GE_1] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_NEG_NEG THEN REWRITE_TAC[RING_SUM]);;

let RING_MATRIX_DET_SIMILAR = prove
 (`!(r:A ring) (x:A^N^N) y.
        ring_matrix r x /\ ring_unit r (ring_matrix_det r x) /\
        ring_matrix r y
        ==> ring_matrix_det r
              (ring_matrix_mul r x
                (ring_matrix_mul r y (ring_matrix_inv r x))) =
            ring_matrix_det r y`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MUL; RING_MATRIX_INV;
               RING_MATRIX_DET_INV] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul r (ring_matrix_det r (y:A^N^N))
     (ring_mul r (ring_matrix_det r (x:A^N^N))
       (ring_inv r (ring_matrix_det r x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul r x (ring_mul r y z) =
      ring_mul (r:A ring) y (ring_mul r x z)`) THEN
    SIMP_TAC[RING_MATRIX_DET; RING_INV];
    ASM_SIMP_TAC[RING_MUL_RINV; RING_MUL_RID; RING_MATRIX_DET]]);;

let RING_MATRIX_TRACE_SIMILAR = prove
 (`!(r:A ring) (x:A^N^N) y.
        ring_matrix r x /\ ring_unit r (ring_matrix_det r x) /\
        ring_matrix r y
        ==> ring_matrix_trace r
              (ring_matrix_mul r x
                (ring_matrix_mul r y (ring_matrix_inv r x))) =
            ring_matrix_trace r y`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_TRACE_MUL_SYM o
    lhand o snd) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_INV] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV;
               RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_RID]);;

let RING_MATRIX_CHARPOLY_SIMILAR = prove
 (`!(r:A ring) (x:A^N^N) y.
        ring_matrix r x /\ ring_unit r (ring_matrix_det r x) /\
        ring_matrix r y
        ==> ring_matrix_charpoly r
              (ring_matrix_mul r x
                (ring_matrix_mul r y (ring_matrix_inv r x))) =
            ring_matrix_charpoly r y`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV] THEN
  REWRITE_TAC[ring_matrix_charpoly] THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A^N^N`] RING_MATRIX_MUL_LINV) THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A^N^N`] RING_MATRIX_MUL_RINV) THEN
  ASM_REWRITE_TAC[CART_EQ] THEN
  SIMP_TAC[RING_MATRIX_MUL_COMPONENT; RING_MATRIX_1_COMPONENT] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`; `\i j. (x:A^N^N)$i$j`;
                 `\i j. (y:A^N^N)$i$j`;
                 `\i j. (ring_matrix_inv r (x:A^N^N))$i$j`]
                RING_CHARPOLY_SIMILAR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
    ASM_SIMP_TAC[REWRITE_RULE[ring_matrix] RING_MATRIX_INV];
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_CHARPOLY_EQ THEN
    RING_SUM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT]]);;

(* Similar matrices, in the form A = (P B) P^-1 with P in the general linear *)
(* group (the form of RING_MATRIX_SIMILAR_INTERTWINE in matrix_modules.ml    *)
(* and of the canonical forms in linear_algebra.ml): the relation is         *)
(* reflexive, symmetric and transitive on the matrices over r, and similar   *)
(* matrices have the same determinant, trace and characteristic polynomial.  *)
let RING_MATRIX_SIMILAR_REFL = prove
 (`!r (A:A^N^N).
        ring_matrix r A
        ==> ?P. P IN group_carrier(general_linear_group r) /\
                A = ring_matrix_mul r (ring_matrix_mul r P A)
                                      (ring_matrix_inv r P)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `ring_matrix_1 r:A^N^N` THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_1] THEN
  MP_TAC(ISPEC `general_linear_group r:(A^N^N)group` GROUP_INV_ID) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_MUL_RID]);;

let RING_MATRIX_SIMILAR_SYM = prove
 (`!r (A:A^N^N) B.
        ring_matrix r A /\ ring_matrix r B
        ==> ((?P. P IN group_carrier(general_linear_group r) /\
                  A = ring_matrix_mul r (ring_matrix_mul r P B)
                                        (ring_matrix_inv r P)) <=>
             (?P. P IN group_carrier(general_linear_group r) /\
                  B = ring_matrix_mul r (ring_matrix_mul r P A)
                                        (ring_matrix_inv r P)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A^N^N` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_matrix_inv r (P:A^N^N)` THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_INV; RING_MATRIX_DET_INV; RING_UNIT_INV;
               RING_MATRIX_INV_INV; RING_MATRIX_MUL; RING_MATRIX_MUL_ASSOC;
               RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_LID] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV; RING_MATRIX_MUL;
               RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_RID]);;

let RING_MATRIX_SIMILAR_TRANS = prove
 (`!r (A:A^N^N) B C.
        ring_matrix r C /\
        (?P. P IN group_carrier(general_linear_group r) /\
             A = ring_matrix_mul r (ring_matrix_mul r P B)
                                   (ring_matrix_inv r P)) /\
        (?P. P IN group_carrier(general_linear_group r) /\
             B = ring_matrix_mul r (ring_matrix_mul r P C)
                                   (ring_matrix_inv r P))
        ==> ?P. P IN group_carrier(general_linear_group r) /\
                A = ring_matrix_mul r (ring_matrix_mul r P C)
                                      (ring_matrix_inv r P)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `P:A^N^N` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
   (X_CHOOSE_THEN `Q:A^N^N` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  EXISTS_TAC `ring_matrix_mul r (P:A^N^N) (Q:A^N^N):A^N^N` THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MUL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP]) THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MUL; RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL;
               RING_MATRIX_INV]);;

let RING_MATRIX_SIMILAR_DET_TRACE_CHARPOLY = prove
 (`!r (A:A^N^N) B.
        ring_matrix r B /\
        (?P. P IN group_carrier(general_linear_group r) /\
             A = ring_matrix_mul r (ring_matrix_mul r P B)
                                   (ring_matrix_inv r P))
        ==> ring_matrix_det r A = ring_matrix_det r B /\
            ring_matrix_trace r A = ring_matrix_trace r B /\
            ring_matrix_charpoly r A = ring_matrix_charpoly r B`,
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV;
               RING_MATRIX_DET_SIMILAR; RING_MATRIX_TRACE_SIMILAR;
               RING_MATRIX_CHARPOLY_SIMILAR]);;

let RING_MATRIX_TRACE_MAT2 = prove
 (`!r a b c d:A.
        a IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_trace r (ring_mat2 a b c d) = ring_add r a d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_matrix_trace; DIMINDEX_2] THEN
  ASM_SIMP_TAC[RING_SUM_NUMSEG_2; RING_MAT2_COMPONENT]);;

let RING_MATRIX_TRACE_DET_2 = prove
 (`!(k:A ring) (m:A^2^2).
        ring_matrix k m
        ==> ring_matrix_trace k m = ring_add k (m$1$1) (m$2$2) /\
            ring_matrix_det k m =
            ring_sub k (ring_mul k (m$1$1) (m$2$2))
              (ring_mul k (m$1$2) (m$2$1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[RING_MAT2_EXPAND] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2;
    RING_MAT2_COMPONENT]);;

(* The Cayley-Hamilton equation m^2 = (tr m) m - (det m) 1 of a 2 x 2        *)
(* matrix, multiplied by y and under the trace.                              *)
let RING_MATRIX_TRACE_CAYLEY_HAMILTON_2 = prove
 (`!r (m:A^2^2) y.
        ring_matrix r m /\ ring_matrix r y
        ==> ring_matrix_trace r
              (ring_matrix_mul r m (ring_matrix_mul r m y)) =
            ring_sub r
             (ring_mul r (ring_matrix_trace r m)
                         (ring_matrix_trace r (ring_matrix_mul r m y)))
             (ring_mul r (ring_matrix_det r m) (ring_matrix_trace r y))`,
  let tac th =
    REPEAT(W(fun (asl,w) ->
      let t = find_term (can (PART_MATCH (lhand o rand) th)) w in
      MP_TAC(PART_MATCH (lhand o rand) th t) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
                      DISCH_THEN SUBST1_TAC])) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_2_2] THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBST1_TAC(ISPEC t RING_MAT2_EXPAND))
   [`m:A^2^2`; `y:A^2^2`] THEN
  tac RING_MATRIX_MUL_MAT2 THEN tac RING_MATRIX_DET_MAT2 THEN
  tac RING_MATRIX_TRACE_MAT2 THEN RING_TAC);;

let RING_MATRIX_CHARPOLY_EQ_2 = prove
 (`!r (m1:A^2^2) (m2:A^2^2).
        ring_matrix r m1 /\ ring_matrix r m2
        ==> (ring_matrix_charpoly r m1 = ring_matrix_charpoly r m2 <=>
             ring_matrix_trace r m1 = ring_matrix_trace r m2 /\
             ring_matrix_det r m1 = ring_matrix_det r m2)`,
  REWRITE_TAC[ring_matrix; ring_matrix_charpoly; ring_matrix_trace;
              ring_matrix_det; DIMINDEX_2] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `1..2`; `\i j. (m1:A^2^2)$i$j`;
                 `\i j. (m2:A^2^2)$i$j`] RING_CHARPOLY_EQ_CARD_2) THEN
  REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG; IN_NUMSEG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Scalar matrices: ring_matrix_scalar r c has c on the diagonal and 0       *)
(* elsewhere, so it is c times the identity matrix                           *)
(* (RING_MATRIX_SCALAR_CMUL). They commute with all matrices; those with c a *)
(* unit are in GL_N(r) and those with c^N = 1 in SL_N(r). (They are the      *)
(* centres of these groups, and the projective groups are the quotients by   *)
(* them: see below, after the transvections.)                                *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_scalar = new_definition
 `(ring_matrix_scalar (r:A ring) (c:A)):A^N^N =
        lambda i j. if i = j then c else ring_0 r`;;

let RING_MATRIX_SCALAR_COMPONENT = prove
 (`!r (c:A) i j.
        1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
        ==> (ring_matrix_scalar r c:A^N^N)$i$j =
            if i = j then c else ring_0 r`,
  SIMP_TAC[ring_matrix_scalar; LAMBDA_BETA]);;

let RING_MATRIX_SCALAR = prove
 (`!r (c:A).
        ring_matrix r (ring_matrix_scalar r c:A^N^N) <=> c IN ring_carrier r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPECL [`1`; `1`]) THEN
    SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; LE_REFL; DIMINDEX_GE_1];
    SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]]);;

let RING_MATRIX_SCALAR_1 = prove
 (`!r:A ring. ring_matrix_scalar r (ring_1 r):A^N^N = ring_matrix_1 r`,
  SIMP_TAC[CART_EQ; RING_MATRIX_SCALAR_COMPONENT; RING_MATRIX_1_COMPONENT]);;

let RING_MATRIX_SCALAR_CMUL = prove
 (`!r c:A.
        c IN ring_carrier r
        ==> ring_matrix_scalar r c:A^N^N =
            ring_matrix_cmul r c (ring_matrix_1 r)`,
  SIMP_TAC[CART_EQ; RING_MATRIX_SCALAR_COMPONENT; RING_MATRIX_CMUL_COMPONENT;
           RING_MATRIX_1_COMPONENT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO]);;

let RING_MATRIX_MUL_SCALAR = prove
 (`!r c (m:A^N^N).
        c IN ring_carrier r /\ ring_matrix r m
        ==> ring_matrix_mul r (ring_matrix_scalar r c) m =
            ring_matrix_cmul r c m /\
            ring_matrix_mul r m (ring_matrix_scalar r c) =
            ring_matrix_cmul r c m`,
  SIMP_TAC[RING_MATRIX_SCALAR_CMUL; RING_MATRIX_MUL_LMUL; RING_MATRIX_MUL_RMUL;
           RING_MATRIX_1; RING_MATRIX_MUL_LID; RING_MATRIX_MUL_RID]);;

let RING_MATRIX_SCALAR_CENTRAL = prove
 (`!r c (m:A^N^N).
        c IN ring_carrier r /\ ring_matrix r m
        ==> ring_matrix_mul r (ring_matrix_scalar r c) m =
            ring_matrix_mul r m (ring_matrix_scalar r c)`,
  SIMP_TAC[RING_MATRIX_MUL_SCALAR]);;

let RING_MATRIX_SCALAR_MUL = prove
 (`!r c d:A.
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r (ring_matrix_scalar r c)
                              (ring_matrix_scalar r d):A^N^N =
            ring_matrix_scalar r (ring_mul r c d)`,
  SIMP_TAC[RING_MATRIX_SCALAR_CMUL; RING_MUL; RING_MATRIX_MUL_LMUL;
           RING_MATRIX_CMUL; RING_MATRIX_1; RING_MATRIX_MUL_LID;
           RING_MATRIX_CMUL_ASSOC]);;

let RING_MATRIX_DET_SCALAR = prove
 (`!r c:A.
        c IN ring_carrier r
        ==> ring_matrix_det r (ring_matrix_scalar r c:A^N^N) =
            ring_pow r c (dimindex(:N))`,
  SIMP_TAC[RING_MATRIX_SCALAR_CMUL; RING_MATRIX_DET_CMUL; RING_MATRIX_1;
           RING_MATRIX_DET_1; RING_MUL_RID; RING_POW]);;

let RING_MATRIX_TRACE_SCALAR_MUL = prove
 (`!(r:A ring) c (m:A^N^N).
        c IN ring_carrier r /\ ring_matrix r m
        ==> ring_matrix_trace r
              (ring_matrix_mul r (ring_matrix_scalar r c) m) =
            ring_mul r c (ring_matrix_trace r m)`,
  SIMP_TAC[RING_MATRIX_MUL_SCALAR; RING_MATRIX_TRACE_CMUL]);;

let RING_MATRIX_DET_SCALAR_MUL = prove
 (`!(r:A ring) c (m:A^N^N).
        c IN ring_carrier r /\ ring_matrix r m
        ==> ring_matrix_det r (ring_matrix_mul r (ring_matrix_scalar r c) m) =
            ring_mul r (ring_pow r c (dimindex(:N))) (ring_matrix_det r m)`,
  SIMP_TAC[RING_MATRIX_MUL_SCALAR; RING_MATRIX_DET_CMUL]);;

let RING_MATRIX_MAP_SCALAR = prove
 (`!r r' (f:A->B) c.
        ring_homomorphism(r,r') f
        ==> ring_matrix_map f (ring_matrix_scalar r c:A^N^N) =
            ring_matrix_scalar r' (f c)`,
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; RING_MATRIX_SCALAR_COMPONENT;
           LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_0]);;

let RING_MATRIX_TRANSP_SCALAR = prove
 (`!r c:A.
        ring_matrix_transp(ring_matrix_scalar r c:A^N^N) =
        ring_matrix_scalar r c`,
  SIMP_TAC[CART_EQ; RING_MATRIX_TRANSP_COMPONENT;
           RING_MATRIX_SCALAR_COMPONENT] THEN
  MESON_TAC[]);;

let RING_MATRIX_SCALAR_EQ_MAT2 = prove
 (`!(r:A ring) c.
        ring_matrix_scalar r c:A^2^2 = ring_mat2 c (ring_0 r) (ring_0 r) c`,
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; ring_matrix_scalar; ring_mat2;
           LAMBDA_BETA; ARITH]);;

let RING_MAT2_EQ_SCALAR = prove
 (`!r a b c d s:A.
        ring_mat2 a b c d = ring_matrix_scalar r s <=>
        a = s /\ b = ring_0 r /\ c = ring_0 r /\ d = s`,
  REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2; RING_MAT2_EQ]);;

let RING_MAT2_EXISTS_SCALAR = prove
 (`!r a b c d:A.
        (?x. ring_mat2 a b c d = ring_matrix_scalar r x) <=>
        b = ring_0 r /\ c = ring_0 r /\ d = a`,
  REWRITE_TAC[RING_MAT2_EQ_SCALAR] THEN MESON_TAC[]);;

let IN_GENERAL_LINEAR_GROUP_SCALAR = prove
 (`!r (c:A).
        ring_matrix_scalar r c:A^N^N IN
        group_carrier(general_linear_group r) <=>
        ring_unit r c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_SCALAR] THEN
  ASM_CASES_TAC `(c:A) IN ring_carrier r` THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR; RING_UNIT_POW_EQ; DIMINDEX_NONZERO] THEN
  ASM_MESON_TAC[RING_UNIT_IN_CARRIER]);;

let IN_SPECIAL_LINEAR_GROUP_SCALAR = prove
 (`!r (c:A).
        ring_matrix_scalar r c:A^N^N IN
        group_carrier(special_linear_group r) <=>
        c IN ring_carrier r /\ ring_pow r c (dimindex(:N)) = ring_1 r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_SCALAR] THEN
  MESON_TAC[RING_MATRIX_DET_SCALAR]);;

(* ------------------------------------------------------------------------- *)
(* Matrices with a single nonzero entry and transvections (elementary        *)
(* matrices): ring_matrix_single r i j c has c at (i,j) and 0 elsewhere, and *)
(* ring_matrix_transvection r i j c, T_ij(c) for short, has 1 on the         *)
(* diagonal, c at (i,j) and 0 elsewhere; it is the identity if i = j or an   *)
(* index is out of range. A matrix that commutes with all transvections is   *)
(* scalar, so the centres of GL_N(r) and SL_N(r) are the scalar matrices in  *)
(* them.                                                                     *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_single = new_definition
 `(ring_matrix_single (r:A ring) i j c):A^N^M =
        lambda k l. if k = i /\ l = j then c else ring_0 r`;;

let RING_MATRIX_SINGLE_COMPONENT = prove
 (`!r i j (c:A) k l.
        1 <= k /\ k <= dimindex(:M) /\ 1 <= l /\ l <= dimindex(:N)
        ==> (ring_matrix_single r i j c:A^N^M)$k$l =
            if k = i /\ l = j then c else ring_0 r`,
  SIMP_TAC[ring_matrix_single; LAMBDA_BETA]);;

let RING_MATRIX_SINGLE = prove
 (`!r i j (c:A).
        c IN ring_carrier r
        ==> ring_matrix r (ring_matrix_single r i j c:A^N^M)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_SINGLE_COMPONENT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]);;

let RING_MATRIX_MUL_SINGLE = prove
 (`(!r (m:A^N^M) i j (c:A) k l.
        ring_matrix r m /\ c IN ring_carrier r /\
        1 <= i /\ i <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:P)
        ==> (ring_matrix_mul r m (ring_matrix_single r i j c:A^P^N))$k$l =
            if l = j then ring_mul r (m$k$i) c else ring_0 r) /\
   (!r (m:A^P^N) i j (c:A) k l.
        ring_matrix r m /\ c IN ring_carrier r /\
        1 <= j /\ j <= dimindex(:N) /\ 1 <= k /\ k <= dimindex(:M)
        ==> (ring_matrix_mul r (ring_matrix_single r i j c:A^N^M) m)$k$l =
            if k = i then ring_mul r c (m$j$l) else ring_0 r)`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THENL
   [INDEX_INRANGE_TAC `k:num`; INDEX_INRANGE_TAC `l:num`] THEN
  ASM RING_SUM_SIMP_TAC[ring_matrix_mul; ring_matrix_single; LAMBDA_BETA] THEN
  COND_CASES_TAC THEN
  ASM RING_SUM_SIMP_TAC[COND_RAND; COND_RATOR; RING_MUL_LZERO; RING_MUL_RZERO;
                        RING_SUM_DELTA_GEN; RING_SUM_0; IN_NUMSEG; RING_MUL]);;

let ring_matrix_transvection = new_definition
 `(ring_matrix_transvection (r:A ring) i j c):A^N^N =
        lambda k l. if k = l then ring_1 r
                    else if k = i /\ l = j then c else ring_0 r`;;

let RING_MATRIX_TRANSVECTION_COMPONENT = prove
 (`!r i j (c:A) k l.
        1 <= k /\ k <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
        ==> (ring_matrix_transvection r i j c:A^N^N)$k$l =
            if k = l then ring_1 r
            else if k = i /\ l = j then c else ring_0 r`,
  SIMP_TAC[ring_matrix_transvection; LAMBDA_BETA]);;

let RING_MATRIX_TRANSVECTION = prove
 (`!r i j (c:A).
        c IN ring_carrier r
        ==> ring_matrix r (ring_matrix_transvection r i j c:A^N^N)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_TRANSVECTION_COMPONENT] THEN
  REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[RING_0; RING_1]);;

let RING_MATRIX_TRANSVECTION_EQ_1 = prove
 (`!r i j (c:A).
        ~(~(i = j) /\ 1 <= i /\ i <= dimindex(:N) /\
          1 <= j /\ j <= dimindex(:N))
        ==> ring_matrix_transvection r i j c:A^N^N = ring_matrix_1 r`,
  REPEAT STRIP_TAC THEN SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_TRANSVECTION_COMPONENT;
               RING_MATRIX_1_COMPONENT] THEN
  ASM_CASES_TAC `k:num = l` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let RING_MATRIX_TRANSVECTION_ADD = prove
 (`!r i j (c:A).
        c IN ring_carrier r /\ ~(i = j)
        ==> ring_matrix_transvection r i j c:A^N^N =
            ring_matrix_add r (ring_matrix_1 r) (ring_matrix_single r i j c)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_TRANSVECTION_COMPONENT; RING_MATRIX_ADD_COMPONENT;
               RING_MATRIX_1_COMPONENT; RING_MATRIX_SINGLE_COMPONENT] THEN
  ASM_CASES_TAC `k:num = l` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~(l:num = i /\ l = j)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[]; SIMP_TAC[RING_ADD_RZERO; RING_1]];
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0]]);;

let RING_MATRIX_DET_TRANSVECTION = prove
 (`!r i j (c:A).
        ring_matrix_det r (ring_matrix_transvection r i j c:A^N^N) = ring_1 r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix_transvection; RING_MATRIX_DET_LAMBDA] THEN
  DISJ_CASES_TAC(ARITH_RULE `i:num <= j \/ j <= i`) THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_UPPERTRIANGULAR o
      lhand o snd);
    W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_LOWERTRIANGULAR o
      lhand o snd)] THEN
  REWRITE_TAC[FINITE_NUMSEG; RING_PRODUCT_1] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_ARITH_TAC);;

let IN_GENERAL_LINEAR_GROUP_TRANSVECTION = prove
 (`!r i j (c:A).
        c IN ring_carrier r
        ==> ring_matrix_transvection r i j c:A^N^N IN
            group_carrier(general_linear_group r)`,
  SIMP_TAC[IN_GENERAL_LINEAR_GROUP; RING_MATRIX_TRANSVECTION;
           RING_MATRIX_DET_TRANSVECTION; RING_UNIT_1]);;

let IN_SPECIAL_LINEAR_GROUP_TRANSVECTION = prove
 (`!r i j (c:A).
        c IN ring_carrier r
        ==> ring_matrix_transvection r i j c:A^N^N IN
            group_carrier(special_linear_group r)`,
  SIMP_TAC[IN_SPECIAL_LINEAR_GROUP; RING_MATRIX_TRANSVECTION;
           RING_MATRIX_DET_TRANSVECTION]);;

(* Column and row operations: m T_ij(c) is m with c times column i added to  *)
(* column j, and T_ij(c) m is m with c times row j added to row i.           *)
let RING_MATRIX_MUL_TRANSVECTION = prove
 (`(!r (m:A^N^N) i j c k l.
        ring_matrix r m /\ c IN ring_carrier r /\ ~(i = j) /\
        1 <= i /\ i <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
        ==> (ring_matrix_mul r m (ring_matrix_transvection r i j c))$k$l =
            if l = j then ring_add r (m$k$l) (ring_mul r (m$k$i) c)
            else m$k$l) /\
   (!r (m:A^N^N) i j c k l.
        ring_matrix r m /\ c IN ring_carrier r /\ ~(i = j) /\
        1 <= j /\ j <= dimindex(:N) /\ 1 <= k /\ k <= dimindex(:N)
        ==> (ring_matrix_mul r (ring_matrix_transvection r i j c) m)$k$l =
            if k = i then ring_add r (m$k$l) (ring_mul r c (m$j$l))
            else m$k$l)`,
  REPEAT STRIP_TAC THENL
   [INDEX_INRANGE_TAC `k:num`; INDEX_INRANGE_TAC `l:num`] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRANSVECTION_ADD; RING_MATRIX_ADD_LDISTRIB;
               RING_MATRIX_ADD_RDISTRIB; RING_MATRIX_1; RING_MATRIX_SINGLE;
               RING_MATRIX_ADD_COMPONENT; RING_MATRIX_MUL_RID;
               RING_MATRIX_MUL_LID; RING_MATRIX_MUL_SINGLE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
  ASM_SIMP_TAC[RING_ADD_RZERO]);;

let RING_MATRIX_COMMUTES_TRANSVECTIONS = prove
 (`!r (m:A^N^N).
        ring_matrix r m /\
        (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
               ~(i = j)
               ==> ring_matrix_mul r m
                     (ring_matrix_transvection r i j (ring_1 r)) =
                   ring_matrix_mul r
                     (ring_matrix_transvection r i j (ring_1 r)) m)
        ==> m = ring_matrix_scalar r (m$1$1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comm")) THEN
  ASSUME_TAC(REWRITE_RULE[ring_matrix] (ASSUME `ring_matrix r (m:A^N^N)`)) THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_SCALAR_COMPONENT] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ASM_CASES_TAC `k = 1` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "comm" (MP_TAC o SPECL [`k:num`; `1`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL; DIMINDEX_GE_1]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\a:A^N^N. a$k$1`) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_TRANSVECTION; LE_REFL; DIMINDEX_GE_1;
                 RING_1; RING_MUL_RID; RING_MUL_LID] THEN
    ASM_SIMP_TAC[RING_ADD_LCANCEL; LE_REFL; DIMINDEX_GE_1];
    USE_THEN "comm" (MP_TAC o SPECL [`l:num`; `k:num`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\a:A^N^N. a$k$k`) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_TRANSVECTION; RING_1; RING_MUL_RID] THEN
    ASM_SIMP_TAC[RING_ADD_EQ_LEFT]]);;

let GROUP_CENTRE_GENERAL_LINEAR_GROUP = prove
 (`!r:A ring.
        group_centralizer (general_linear_group r:(A^N^N)group)
                          (group_carrier(general_linear_group r)) =
        {ring_matrix_scalar r c | c | ring_unit r c}`,
  GEN_TAC THEN SIMP_TAC[GROUP_CENTRALIZER; SUBSET_REFL] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `m:A^N^N` THEN
  EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `(m:A^N^N)$1$1` THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_COMMUTES_TRANSVECTIONS THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_matrix_transvection r i j (ring_1 r):A^N^N IN
        group_carrier(general_linear_group r)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_TRANSVECTION; RING_1];
        ASM_MESON_TAC[GENERAL_LINEAR_GROUP]];
      DISCH_THEN(fun th ->
        MP_TAC(ISPECL [`r:A ring`; `(m:A^N^N)$1$1`]
                      IN_GENERAL_LINEAR_GROUP_SCALAR) THEN
        REWRITE_TAC[GSYM th]) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]]);;

let GROUP_CENTRE_SPECIAL_LINEAR_GROUP = prove
 (`!r:A ring.
        group_centralizer (special_linear_group r:(A^N^N)group)
                          (group_carrier(special_linear_group r)) =
        {ring_matrix_scalar r c | c |
         c IN ring_carrier r /\ ring_pow r c (dimindex(:N)) = ring_1 r}`,
  GEN_TAC THEN SIMP_TAC[GROUP_CENTRALIZER; SUBSET_REFL] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `m:A^N^N` THEN
  EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `(m:A^N^N)$1$1` THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_COMMUTES_TRANSVECTIONS THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[IN_SPECIAL_LINEAR_GROUP]; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_matrix_transvection r i j (ring_1 r):A^N^N IN
        group_carrier(special_linear_group r)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_TRANSVECTION; RING_1];
        ASM_SMT_TAC[SPECIAL_LINEAR_GROUP]];
      DISCH_THEN(fun th ->
        MP_TAC(ISPECL [`r:A ring`; `(m:A^N^N)$1$1`]
                      IN_SPECIAL_LINEAR_GROUP_SCALAR) THEN
        REWRITE_TAC[GSYM th]) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_SCALAR] THEN
    REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The projective groups. The scalar matrices of GL_N(r), those with c a     *)
(* unit, and of SL_N(r), those with c^N = 1, are the centres of these groups *)
(* and hence normal subgroups; PGL_N(r) and PSL_N(r) are the quotients of    *)
(* GL_N(r) and SL_N(r) by them. Over a field these are the usual projective  *)
(* groups; over a ring that is not a field, the points of the group scheme   *)
(* PGL_N over r can form a larger group than this quotient.                  *)
(* ------------------------------------------------------------------------- *)

let SCALAR_NORMAL_SUBGROUP_OF_GENERAL_LINEAR_GROUP = prove
 (`!r:A ring.
        {ring_matrix_scalar r c:A^N^N | c | ring_unit r c}
        normal_subgroup_of general_linear_group r`,
  GEN_TAC THEN REWRITE_TAC[GSYM GROUP_CENTRE_GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC NORMAL_SUBGROUP_CENTRALIZER THEN
  REWRITE_TAC[CARRIER_NORMAL_SUBGROUP_OF]);;

let SCALAR_NORMAL_SUBGROUP_OF_SPECIAL_LINEAR_GROUP = prove
 (`!r:A ring.
        {ring_matrix_scalar r c:A^N^N | c |
         c IN ring_carrier r /\ ring_pow r c (dimindex(:N)) = ring_1 r}
        normal_subgroup_of special_linear_group r`,
  GEN_TAC THEN REWRITE_TAC[GSYM GROUP_CENTRE_SPECIAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC NORMAL_SUBGROUP_CENTRALIZER THEN
  REWRITE_TAC[CARRIER_NORMAL_SUBGROUP_OF]);;

let projective_general_linear_group = new_definition
 `projective_general_linear_group (r:A ring) =
        quotient_group (general_linear_group r:(A^N^N)group)
                       {ring_matrix_scalar r c | c | ring_unit r c}`;;

let projective_special_linear_group = new_definition
 `projective_special_linear_group (r:A ring) =
        quotient_group (special_linear_group r:(A^N^N)group)
          {ring_matrix_scalar r c | c |
           c IN ring_carrier r /\ ring_pow r c (dimindex(:N)) = ring_1 r}`;;

let GROUP_EPIMORPHISM_PROJECTIVE_GENERAL_LINEAR_GROUP = prove
 (`!r:A ring.
        group_epimorphism
         (general_linear_group r:(A^N^N)group,
          projective_general_linear_group r)
         (right_coset (general_linear_group r)
                      {ring_matrix_scalar r c | c | ring_unit r c})`,
  REWRITE_TAC[projective_general_linear_group] THEN
  SIMP_TAC[GROUP_EPIMORPHISM_RIGHT_COSET;
           SCALAR_NORMAL_SUBGROUP_OF_GENERAL_LINEAR_GROUP]);;

let GROUP_EPIMORPHISM_PROJECTIVE_SPECIAL_LINEAR_GROUP = prove
 (`!r:A ring.
        group_epimorphism
         (special_linear_group r:(A^N^N)group,
          projective_special_linear_group r)
         (right_coset (special_linear_group r)
           {ring_matrix_scalar r c | c |
            c IN ring_carrier r /\ ring_pow r c (dimindex(:N)) = ring_1 r})`,
  REWRITE_TAC[projective_special_linear_group] THEN
  SIMP_TAC[GROUP_EPIMORPHISM_RIGHT_COSET;
           SCALAR_NORMAL_SUBGROUP_OF_SPECIAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Products of transvections: T_ij(a) T_ij(b) = T_ij(a + b) and T_ij(0) = 1, *)
(* so the inverse of T_ij(c) is T_ij(-c); for distinct i, j, k the           *)
(* commutator T_ik(c) T_kj(1) T_ik(-c) T_kj(-1) is T_ij(c); the Weyl element *)
(* w = T_ij(1) T_ji(-1) T_ij(1) satisfies w T_ij(c) = T_ji(-c) w, so that    *)
(* T_ij(c) and T_ji(-c) are conjugate in SL_N(r).                            *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_TRANSVECTION_0 = prove
 (`!(r:A ring) i j.
        ring_matrix_transvection r i j (ring_0 r):A^N^N = ring_matrix_1 r`,
  SIMP_TAC[CART_EQ; RING_MATRIX_TRANSVECTION_COMPONENT;
           RING_MATRIX_1_COMPONENT; COND_ID]);;

let RING_MATRIX_TRANSVECTION_MUL = prove
 (`!r i j (a:A) b.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_matrix_mul r (ring_matrix_transvection r i j a)
                              (ring_matrix_transvection r i j b):A^N^N =
            ring_matrix_transvection r i j (ring_add r a b)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `~(i:num = j) /\ 1 <= i /\ i <= dimindex(:N) /\
    1 <= j /\ j <= dimindex(:N)`
  THENL
   [FIRST_X_ASSUM STRIP_ASSUME_TAC;
    ASM_SIMP_TAC[RING_MATRIX_TRANSVECTION_EQ_1; RING_MATRIX_MUL_LID;
                 RING_MATRIX_1]] THEN
  SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_TRANSVECTION; RING_MATRIX_TRANSVECTION;
               RING_ADD; RING_MATRIX_TRANSVECTION_COMPONENT] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO; RING_ADD_LZERO;
               RING_ADD_SYM; RING_0; RING_1] THEN
  ASM_SMT_TAC[]);;

let RING_MATRIX_TRANSVECTION_MUL_NEG = prove
 (`!r i j (c:A).
        c IN ring_carrier r
        ==> ring_matrix_mul r (ring_matrix_transvection r i j c)
                              (ring_matrix_transvection r i j (ring_neg r c)) =
            ring_matrix_1 r:A^N^N`,
  SIMP_TAC[RING_MATRIX_TRANSVECTION_MUL; RING_NEG; RING_ADD_RNEG;
           RING_MATRIX_TRANSVECTION_0]);;

let SPECIAL_LINEAR_GROUP_INV_TRANSVECTION = prove
 (`!r i j (c:A).
        c IN ring_carrier r
        ==> group_inv (special_linear_group r)
                      (ring_matrix_transvection r i j c:A^N^N) =
            ring_matrix_transvection r i j (ring_neg r c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`special_linear_group r:(A^N^N)group`;
                 `ring_matrix_transvection r i j c:A^N^N`;
                 `ring_matrix_transvection r i j (ring_neg r c):A^N^N`]
         GROUP_LINV_EQ) THEN
  ASM_SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_TRANSVECTION; RING_NEG] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP; RING_MATRIX_TRANSVECTION_MUL_NEG]);;

let RING_MATRIX_TRANSVECTION_COMMUTATOR = prove
 (`!r i j k (c:A).
        c IN ring_carrier r /\ 1 <= k /\ k <= dimindex(:N) /\
        ~(i = j) /\ ~(i = k) /\ ~(j = k)
        ==> ring_matrix_mul r (ring_matrix_transvection r i k c)
             (ring_matrix_mul r (ring_matrix_transvection r k j (ring_1 r))
               (ring_matrix_mul r
                 (ring_matrix_transvection r i k (ring_neg r c))
                 (ring_matrix_transvection r k j
                   (ring_neg r (ring_1 r))))):A^N^N =
            ring_matrix_transvection r i j c`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> ASM_CASES_TAC t THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RING_MATRIX_TRANSVECTION_EQ_1; RING_MATRIX_MUL_LID;
                 RING_MATRIX_MUL_RID; RING_MATRIX_TRANSVECTION; RING_NEG;
                 RING_1; RING_MATRIX_TRANSVECTION_MUL_NEG; RING_MATRIX_1]])
   [`1 <= i`; `i <= dimindex(:N)`; `1 <= j`; `j <= dimindex(:N)`] THEN
  SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `a:num` THEN STRIP_TAC THEN X_GEN_TAC `b:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_TRANSVECTION; RING_MATRIX_TRANSVECTION;
               RING_MATRIX_MUL; RING_NEG; RING_1] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRANSVECTION_COMPONENT] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO; RING_ADD_LZERO;
               RING_MUL_LZERO; RING_MUL_LID; RING_ADD_LNEG; RING_ADD_RNEG;
               RING_0; RING_1; RING_NEG; RING_MUL_RNEG; RING_NEG_NEG] THEN
  ASM_SMT_TAC[]);;

let RING_MATRIX_TRANSVECTION_WEYL = prove
 (`!r i j (c:A).
        c IN ring_carrier r
        ==> ring_matrix_mul r
             (ring_matrix_mul r (ring_matrix_transvection r i j (ring_1 r))
               (ring_matrix_mul r
                 (ring_matrix_transvection r j i (ring_neg r (ring_1 r)))
                 (ring_matrix_transvection r i j (ring_1 r))))
             (ring_matrix_transvection r i j c):A^N^N =
            ring_matrix_mul r (ring_matrix_transvection r j i (ring_neg r c))
             (ring_matrix_mul r (ring_matrix_transvection r i j (ring_1 r))
               (ring_matrix_mul r
                 (ring_matrix_transvection r j i (ring_neg r (ring_1 r)))
                 (ring_matrix_transvection r i j (ring_1 r))))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `~(i:num = j) /\ 1 <= i /\ i <= dimindex(:N) /\
    1 <= j /\ j <= dimindex(:N)`
  THENL
   [FIRST_X_ASSUM STRIP_ASSUME_TAC;
    SUBGOAL_THEN
     `~(~(j:num = i) /\ 1 <= j /\ j <= dimindex(:N) /\
        1 <= i /\ i <= dimindex(:N))`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRANSVECTION_EQ_1; RING_MATRIX_MUL_LID;
                 RING_MATRIX_1]] THEN
  SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `a:num` THEN STRIP_TAC THEN X_GEN_TAC `b:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_TRANSVECTION; RING_MATRIX_TRANSVECTION;
               RING_MATRIX_MUL; RING_NEG; RING_1] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRANSVECTION_COMPONENT] THEN
  MAP_EVERY (fun t -> ASM_CASES_TAC t THEN ASM_REWRITE_TAC[])
   [`a:num = i`; `a:num = j`; `b:num = i`; `b:num = j`; `a:num = b`] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO; RING_ADD_LZERO;
               RING_MUL_LZERO; RING_MUL_LID; RING_ADD_LNEG; RING_ADD_RNEG;
               RING_0; RING_1; RING_NEG; RING_MUL_RNEG; RING_MUL_LNEG;
               RING_NEG_NEG; RING_NEG_0]);;

let SPECIAL_LINEAR_GROUP_TRANSVECTION_CONJUGATE = prove
 (`!r i j (c:A).
        c IN ring_carrier r
        ==> ?w. w IN group_carrier(special_linear_group r) /\
                group_conjugation (special_linear_group r) w
                  (ring_matrix_transvection r i j c:A^N^N) =
                ring_matrix_transvection r j i (ring_neg r c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `i:num`; `j:num`; `c:A`]
         RING_MATRIX_TRANSVECTION_WEYL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `w:A^N^N =
    ring_matrix_mul r (ring_matrix_transvection r i j (ring_1 r))
     (ring_matrix_mul r
       (ring_matrix_transvection r j i (ring_neg r (ring_1 r)))
       (ring_matrix_transvection r i j (ring_1 r)))` THEN
  DISCH_TAC THEN EXISTS_TAC `w:A^N^N` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [EXPAND_TAC "w" THEN
    REPEAT(MATCH_MP_TAC IN_SPECIAL_LINEAR_GROUP_MUL THEN CONJ_TAC) THEN
    SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_TRANSVECTION; RING_NEG; RING_1];
    DISCH_TAC THEN
    ASM_SIMP_TAC[group_conjugation; IN_SPECIAL_LINEAR_GROUP_TRANSVECTION;
                 RING_NEG; GROUP_RULE
                  `group_mul G a (group_mul G x (group_inv G a)) = y <=>
                   group_mul G a x:A^N^N = group_mul G y a`] THEN
    ASM_REWRITE_TAC[SPECIAL_LINEAR_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* Upper and lower triangular matrices: products and inverses of such        *)
(* matrices are triangular again, and the determinant is the product of the  *)
(* diagonal entries. The triangular and the diagonal matrices of GL_N(r),    *)
(* the upper triangular matrices of SL_N(r), and in both groups the          *)
(* unipotent matrices, upper triangular with 1 on the diagonal, form         *)
(* subgroups.                                                                *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_uppertriangular = new_definition
 `ring_matrix_uppertriangular (r:A ring) (m:A^N^N) <=>
        !i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
              j < i
              ==> m$i$j = ring_0 r`;;

let ring_matrix_lowertriangular = new_definition
 `ring_matrix_lowertriangular (r:A ring) (m:A^N^N) <=>
        !i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
              i < j
              ==> m$i$j = ring_0 r`;;

let RING_MATRIX_UPPERTRIANGULAR_TRANSP = prove
 (`!r (m:A^N^N).
        ring_matrix_uppertriangular r (ring_matrix_transp m) <=>
        ring_matrix_lowertriangular r m`,
  REWRITE_TAC[ring_matrix_uppertriangular; ring_matrix_lowertriangular] THEN
  SIMP_TAC[RING_MATRIX_TRANSP_COMPONENT] THEN MESON_TAC[]);;

let RING_MATRIX_LOWERTRIANGULAR_TRANSP = prove
 (`!r (m:A^N^N).
        ring_matrix_lowertriangular r (ring_matrix_transp m) <=>
        ring_matrix_uppertriangular r m`,
  REWRITE_TAC[ring_matrix_uppertriangular; ring_matrix_lowertriangular] THEN
  SIMP_TAC[RING_MATRIX_TRANSP_COMPONENT] THEN MESON_TAC[]);;

let RING_MATRIX_UPPERTRIANGULAR_1 = prove
 (`!r:A ring. ring_matrix_uppertriangular r (ring_matrix_1 r:A^N^N)`,
  SIMP_TAC[ring_matrix_uppertriangular; RING_MATRIX_1_COMPONENT] THEN
  MESON_TAC[LT_REFL]);;

let RING_MATRIX_LOWERTRIANGULAR_1 = prove
 (`!r:A ring. ring_matrix_lowertriangular r (ring_matrix_1 r:A^N^N)`,
  SIMP_TAC[ring_matrix_lowertriangular; RING_MATRIX_1_COMPONENT] THEN
  MESON_TAC[LT_REFL]);;

let RING_MATRIX_UPPERTRIANGULAR_MUL = prove
 (`!r (m1:A^N^N) m2.
        ring_matrix r m1 /\ ring_matrix r m2 /\
        ring_matrix_uppertriangular r m1 /\ ring_matrix_uppertriangular r m2
        ==> ring_matrix_uppertriangular r (ring_matrix_mul r m1 m2) /\
            !i. 1 <= i /\ i <= dimindex(:N)
                ==> (ring_matrix_mul r m1 m2)$i$i =
                    ring_mul r (m1$i$i) (m2$i$i)`,
  REWRITE_TAC[ring_matrix; ring_matrix_uppertriangular] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT] THENL
   [MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `s:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_CASES_TAC `s:num < i` THEN ASM_SIMP_TAC[RING_MUL_LZERO] THEN
    SUBGOAL_THEN `(m2:A^N^N)$s$j = ring_0 r` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[RING_MUL_RZERO]];
    TRANS_TAC EQ_TRANS
     `ring_sum (r:A ring) (1..dimindex(:N))
       (\s. if s = i then ring_mul r ((m1:A^N^N)$i$i) ((m2:A^N^N)$i$i)
            else ring_0 r)` THEN
    CONJ_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; RING_MUL]] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_CASES_TAC `s:num = i` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP
     (ARITH_RULE `~(s:num = i) ==> s < i \/ i < s`)) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO]]);;

let RING_MATRIX_LOWERTRIANGULAR_MUL = prove
 (`!r (m1:A^N^N) m2.
        ring_matrix r m1 /\ ring_matrix r m2 /\
        ring_matrix_lowertriangular r m1 /\ ring_matrix_lowertriangular r m2
        ==> ring_matrix_lowertriangular r (ring_matrix_mul r m1 m2) /\
            !i. 1 <= i /\ i <= dimindex(:N)
                ==> (ring_matrix_mul r m1 m2)$i$i =
                    ring_mul r (m1$i$i) (m2$i$i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_matrix_transp(m2:A^N^N)`;
                 `ring_matrix_transp(m1:A^N^N)`]
                RING_MATRIX_UPPERTRIANGULAR_MUL) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRANSP; RING_MATRIX_UPPERTRIANGULAR_TRANSP;
               GSYM RING_MATRIX_TRANSP_MUL] THEN
  STRIP_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRANSP_COMPONENT] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_MUL_SYM THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN ASM_SIMP_TAC[]);;

let RING_MATRIX_DET_UPPERTRIANGULAR = prove
 (`!r (m:A^N^N).
        ring_matrix_uppertriangular r m
        ==> ring_matrix_det r m =
            ring_product r (1..dimindex(:N)) (\i. m$i$i)`,
  REWRITE_TAC[ring_matrix_uppertriangular; ring_matrix_det] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`; `\i j. (m:A^N^N)$i$j`]
                RING_DET_UPPERTRIANGULAR) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG]);;

let RING_MATRIX_DET_LOWERTRIANGULAR = prove
 (`!r (m:A^N^N).
        ring_matrix_lowertriangular r m
        ==> ring_matrix_det r m =
            ring_product r (1..dimindex(:N)) (\i. m$i$i)`,
  REWRITE_TAC[ring_matrix_lowertriangular; ring_matrix_det] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`; `\i j. (m:A^N^N)$i$j`]
                RING_DET_LOWERTRIANGULAR) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG]);;

let RING_MATRIX_UPPERTRIANGULAR_INV = prove
 (`!r (m:A^N^N).
        ring_matrix_uppertriangular r m
        ==> ring_matrix_uppertriangular r (ring_matrix_inv r m)`,
  REWRITE_TAC[ring_matrix_uppertriangular] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_COMPONENT] THEN
  SUBGOAL_THEN
   `ring_cofactor r (1..dimindex(:N)) (\i j. (m:A^N^N)$i$j) j i = ring_0 r`
   (fun th -> SIMP_TAC[th; RING_MUL_RZERO; RING_INV; RING_MATRIX_DET]) THEN
  REWRITE_TAC[ring_cofactor] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `1..dimindex(:N)`;
    `\k l. if k = j then if l = i then ring_1 r else ring_0 r
           else (m:A^N^N)$k$l`] RING_DET_UPPERTRIANGULAR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `j:num` THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let RING_MATRIX_LOWERTRIANGULAR_INV = prove
 (`!r (m:A^N^N).
        ring_matrix_lowertriangular r m
        ==> ring_matrix_lowertriangular r (ring_matrix_inv r m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_matrix_transp(m:A^N^N)`]
                RING_MATRIX_UPPERTRIANGULAR_INV) THEN
  ASM_REWRITE_TAC[RING_MATRIX_INV_TRANSP;
                  RING_MATRIX_UPPERTRIANGULAR_TRANSP]);;

let RING_MATRIX_UPPERTRIANGULAR_MAT2 = prove
 (`!r a b c d:A.
        ring_matrix_uppertriangular r (ring_mat2 a b c d) <=> c = ring_0 r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix_uppertriangular; DIMINDEX_2] THEN
  EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPECL [`2`; `1`]) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    DISCH_THEN(fun th -> SUBGOAL_THEN `i = 2 /\ j = 1`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
      [MP_TAC th THEN ARITH_TAC; ALL_TAC]) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT]]);;

let UPPER_TRIANGULAR_SUBGROUP_OF_GENERAL_LINEAR_GROUP = prove
 (`!r:A ring.
        {m:A^N^N | m IN group_carrier(general_linear_group r) /\
                   ring_matrix_uppertriangular r m}
        subgroup_of general_linear_group r`,
  GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_UPPERTRIANGULAR_1; RING_MATRIX_UPPERTRIANGULAR_INV;
           RING_MATRIX_UPPERTRIANGULAR_MUL]);;

let LOWER_TRIANGULAR_SUBGROUP_OF_GENERAL_LINEAR_GROUP = prove
 (`!r:A ring.
        {m:A^N^N | m IN group_carrier(general_linear_group r) /\
                   ring_matrix_lowertriangular r m}
        subgroup_of general_linear_group r`,
  GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_LOWERTRIANGULAR_1; RING_MATRIX_LOWERTRIANGULAR_INV;
           RING_MATRIX_LOWERTRIANGULAR_MUL]);;

let DIAGONAL_SUBGROUP_OF_GENERAL_LINEAR_GROUP = prove
 (`!r:A ring.
        {m:A^N^N | m IN group_carrier(general_linear_group r) /\
                   ring_matrix_uppertriangular r m /\
                   ring_matrix_lowertriangular r m}
        subgroup_of general_linear_group r`,
  GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_UPPERTRIANGULAR_1; RING_MATRIX_UPPERTRIANGULAR_INV;
           RING_MATRIX_UPPERTRIANGULAR_MUL; RING_MATRIX_LOWERTRIANGULAR_1;
           RING_MATRIX_LOWERTRIANGULAR_INV; RING_MATRIX_LOWERTRIANGULAR_MUL]);;

let UNIPOTENT_SUBGROUP_OF_GENERAL_LINEAR_GROUP = prove
 (`!r:A ring.
        {m:A^N^N | m IN group_carrier(general_linear_group r) /\
                   ring_matrix_uppertriangular r m /\
                   !i. 1 <= i /\ i <= dimindex(:N) ==> m$i$i = ring_1 r}
        subgroup_of general_linear_group r`,
  GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_UPPERTRIANGULAR_1; RING_MATRIX_UPPERTRIANGULAR_INV;
           RING_MATRIX_UPPERTRIANGULAR_MUL; RING_MATRIX_1_COMPONENT;
           RING_MUL_LID; RING_1] THEN
  X_GEN_TAC `m:A^N^N` THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_matrix_inv r (m:A^N^N)`; `m:A^N^N`]
                RING_MATRIX_UPPERTRIANGULAR_MUL) THEN
  ASM_SIMP_TAC[RING_MATRIX_INV; RING_MATRIX_UPPERTRIANGULAR_INV;
               RING_MATRIX_MUL_LINV; RING_MATRIX_1_COMPONENT;
               RING_MATRIX_UPPERTRIANGULAR_1] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^N^N`] RING_MATRIX_INV) THEN
  REWRITE_TAC[ring_matrix] THEN
  DISCH_THEN(MP_TAC o SPECL [`i:num`; `i:num`]) THEN
  ASM_SIMP_TAC[RING_MUL_RID]);;

let UPPER_TRIANGULAR_SUBGROUP_OF_SPECIAL_LINEAR_GROUP = prove
 (`!r:A ring.
        {m:A^N^N | m IN group_carrier(special_linear_group r) /\
                   ring_matrix_uppertriangular r m}
        subgroup_of special_linear_group r`,
  GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_UPPERTRIANGULAR_1; RING_MATRIX_UPPERTRIANGULAR_INV;
           RING_MATRIX_UPPERTRIANGULAR_MUL]);;

let UNIPOTENT_SUBGROUP_OF_SPECIAL_LINEAR_GROUP = prove
 (`!r:A ring.
        {m:A^N^N | m IN group_carrier(special_linear_group r) /\
                   ring_matrix_uppertriangular r m /\
                   !i. 1 <= i /\ i <= dimindex(:N) ==> m$i$i = ring_1 r}
        subgroup_of special_linear_group r`,
  GEN_TAC THEN
  REWRITE_TAC[special_linear_group; SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
  REWRITE_TAC[GSYM special_linear_group] THEN
  CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  MP_TAC(CONJ
   (ISPEC `r:A ring` SPECIAL_LINEAR_SUBGROUP_OF_GENERAL_LINEAR_GROUP)
   (ISPEC `r:A ring` UNIPOTENT_SUBGROUP_OF_GENERAL_LINEAR_GROUP)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_INTER) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_SPECIAL_LINEAR_GROUP;
              IN_GENERAL_LINEAR_GROUP] THEN
  MESON_TAC[RING_UNIT_1]);;

(* ------------------------------------------------------------------------- *)
(* Diagonal matrices: ring_matrix_diagonal r d has d i at (i,i) and 0        *)
(* elsewhere. (It is the matrix made from d, where                           *)
(* ring_matrix_uppertriangular and ring_matrix_lowertriangular above, and    *)
(* diagonal_matrix of Multivariate/determinants.ml, are properties of a      *)
(* matrix.) A product with it on the left multiplies row i by d i, on the    *)
(* right column j by d j; the product of two diagonal matrices is diagonal;  *)
(* conjugation by diag(d) takes T_ij(c) to T_ij(d_i c / d_j); and the        *)
(* determinant is the product of the d i.                                    *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_diagonal = new_definition
 `(ring_matrix_diagonal (r:A ring) (d:num->A)):A^N^N =
        lambda i j. if i = j then d i else ring_0 r`;;

let RING_MATRIX_DIAGONAL_COMPONENT = prove
 (`!r (d:num->A) i j.
        1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
        ==> (ring_matrix_diagonal r d:A^N^N)$i$j =
            if i = j then d i else ring_0 r`,
  SIMP_TAC[ring_matrix_diagonal; LAMBDA_BETA]);;

let RING_MATRIX_DIAGONAL = prove
 (`!r (d:num->A).
        (!i. 1 <= i /\ i <= dimindex(:N) ==> d i IN ring_carrier r)
        ==> ring_matrix r (ring_matrix_diagonal r d:A^N^N)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_DIAGONAL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0]);;

let RING_MATRIX_SCALAR_DIAGONAL = prove
 (`!r c:A. ring_matrix_scalar r c:A^N^N = ring_matrix_diagonal r (\i. c)`,
  SIMP_TAC[CART_EQ; RING_MATRIX_SCALAR_COMPONENT;
           RING_MATRIX_DIAGONAL_COMPONENT]);;

let RING_MATRIX_TRANSP_DIAGONAL = prove
 (`!r (d:num->A).
        ring_matrix_transp(ring_matrix_diagonal r d:A^N^N) =
        ring_matrix_diagonal r d`,
  SIMP_TAC[CART_EQ; RING_MATRIX_TRANSP_COMPONENT;
           RING_MATRIX_DIAGONAL_COMPONENT] THEN
  MESON_TAC[]);;

let RING_MATRIX_MUL_DIAGONAL = prove
 (`(!r (d:num->A) (m:A^N^N) p q.
        ring_matrix r m /\
        (!i. 1 <= i /\ i <= dimindex(:N) ==> d i IN ring_carrier r) /\
        1 <= p /\ p <= dimindex(:N)
        ==> (ring_matrix_mul r (ring_matrix_diagonal r d) m)$p$q =
            ring_mul r (d p) (m$p$q)) /\
   (!r (d:num->A) (m:A^N^N) p q.
        ring_matrix r m /\
        (!i. 1 <= i /\ i <= dimindex(:N) ==> d i IN ring_carrier r) /\
        1 <= q /\ q <= dimindex(:N)
        ==> (ring_matrix_mul r m (ring_matrix_diagonal r d))$p$q =
            ring_mul r (m$p$q) (d q))`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THENL
   [INDEX_INRANGE_TAC `q:num`; INDEX_INRANGE_TAC `p:num`] THEN
  ASM RING_SUM_SIMP_TAC[ring_matrix_mul; ring_matrix_diagonal; LAMBDA_BETA;
                        COND_RAND; COND_RATOR; RING_MUL_LZERO; RING_MUL_RZERO;
                        RING_SUM_DELTA_GEN; IN_NUMSEG; RING_MUL]);;

let RING_MATRIX_DIAGONAL_MUL = prove
 (`!r (d:num->A) e.
        (!i. 1 <= i /\ i <= dimindex(:N)
             ==> d i IN ring_carrier r /\ e i IN ring_carrier r)
        ==> ring_matrix_mul r (ring_matrix_diagonal r d)
                              (ring_matrix_diagonal r e):A^N^N =
            ring_matrix_diagonal r (\i. ring_mul r (d i) (e i))`,
  REPEAT STRIP_TAC THEN SIMP_TAC[CART_EQ] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_DIAGONAL; RING_MATRIX_DIAGONAL;
               RING_MATRIX_DIAGONAL_COMPONENT] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]);;

let RING_MATRIX_TRANSVECTION_DIAGONAL_CONJUGATE = prove
 (`!r (d:num->A) e i j c.
        (!k. 1 <= k /\ k <= dimindex(:N)
             ==> d k IN ring_carrier r /\ e k IN ring_carrier r /\
                 ring_mul r (d k) (e k) = ring_1 r) /\
        c IN ring_carrier r
        ==> ring_matrix_mul r
             (ring_matrix_mul r (ring_matrix_diagonal r d)
                                (ring_matrix_transvection r i j c))
             (ring_matrix_diagonal r e):A^N^N =
            ring_matrix_transvection r i j
             (ring_mul r (ring_mul r (d i) c) (e j))`,
  REPEAT STRIP_TAC THEN SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_DIAGONAL; RING_MATRIX_MUL;
               RING_MATRIX_TRANSVECTION;
               RING_MATRIX_TRANSVECTION_COMPONENT] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_LZERO; RING_MUL_RZERO] THEN
  ASM_MESON_TAC[]);;

let RING_MATRIX_DET_DIAGONAL = prove
 (`!r (d:num->A).
        ring_matrix_det r (ring_matrix_diagonal r d:A^N^N) =
        ring_product r (1..dimindex(:N)) d`,
  REWRITE_TAC[ring_matrix_diagonal; RING_MATRIX_DET_LAMBDA] THEN
  SIMP_TAC[RING_DET_DIAGONAL; FINITE_NUMSEG; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The determinant maps GL_N(r) onto the unit group of r (a unit c is the    *)
(* determinant of a diagonal matrix), so GL_N(r) / SL_N(r) is isomorphic to  *)
(* the unit group, an abelian group. Hence GL_N(r) is solvable exactly when  *)
(* SL_N(r) is; and if PSL_N(r) is solvable then so are SL_N(r), the scalar   *)
(* matrices being central, GL_N(r) and PGL_N(r).                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_EPIMORPHISM_RING_MATRIX_DET = prove
 (`!r:A ring.
        group_epimorphism
         (general_linear_group r:(A^N^N)group,unit_group r)
         (ring_matrix_det r)`,
  GEN_TAC THEN
  REWRITE_TAC[group_epimorphism; GROUP_HOMOMORPHISM_RING_MATRIX_DET] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; UNIT_GROUP; EXTENSION; IN_IMAGE;
              IN_ELIM_THM] THEN
  X_GEN_TAC `c:A` THEN EQ_TAC THENL [MESON_TAC[]; DISCH_TAC] THEN
  EXISTS_TAC
   `ring_matrix_diagonal r (\i. if i = 1 then c else ring_1 r):A^N^N` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_REWRITE_TAC[RING_MATRIX_DET_DIAGONAL; RING_PRODUCT_DELTA; IN_NUMSEG;
                  LE_REFL; DIMINDEX_GE_1] THEN
  MATCH_MP_TAC RING_MATRIX_DIAGONAL THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[RING_1]);;

let ISOMORPHIC_QUOTIENT_GENERAL_LINEAR_GROUP = prove
 (`!r:A ring.
        quotient_group (general_linear_group r:(A^N^N)group)
                       (group_carrier(special_linear_group r))
        isomorphic_group unit_group r`,
  GEN_TAC THEN REWRITE_TAC[GSYM GROUP_KERNEL_RING_MATRIX_DET] THEN
  MATCH_MP_TAC FIRST_GROUP_EPIMORPHISM_THEOREM THEN
  REWRITE_TAC[GROUP_EPIMORPHISM_RING_MATRIX_DET]);;

let SOLVABLE_GENERAL_LINEAR_GROUP_EQ_SPECIAL = prove
 (`!r:A ring.
        solvable_group(general_linear_group r:(A^N^N)group) <=>
        solvable_group(special_linear_group r:(A^N^N)group)`,
  GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[special_linear_group] THEN
    MATCH_MP_TAC SOLVABLE_GROUP_SUBGROUP THEN
    ASM_REWRITE_TAC[SPECIAL_LINEAR_SUBGROUP_OF_GENERAL_LINEAR_GROUP];
    MATCH_MP_TAC SOLVABLE_GROUP_SOLVABLE_QUOTIENT THEN
    EXISTS_TAC `group_carrier(special_linear_group r:(A^N^N)group)` THEN
    REWRITE_TAC[SPECIAL_LINEAR_NORMAL_SUBGROUP_OF_GENERAL_LINEAR_GROUP] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th))) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN
      REWRITE_TAC[special_linear_group];
      MATCH_MP_TAC ABELIAN_IMP_SOLVABLE_GROUP THEN
      MESON_TAC[ISOMORPHIC_QUOTIENT_GENERAL_LINEAR_GROUP;
                ISOMORPHIC_GROUP_ABELIANNESS; ABELIAN_UNIT_GROUP]]]);;

let SOLVABLE_LINEAR_GROUPS_FROM_PROJECTIVE_SPECIAL = prove
 (`!r:A ring.
        solvable_group(projective_special_linear_group r:((A^N^N)->bool)group)
        ==> solvable_group(special_linear_group r:(A^N^N)group) /\
            solvable_group(general_linear_group r:(A^N^N)group) /\
            solvable_group(projective_general_linear_group r:
                             ((A^N^N)->bool)group)`,
  let lemma = prove
   (`!r:A ring.
          solvable_group
           (projective_special_linear_group r:((A^N^N)->bool)group)
          ==> solvable_group(special_linear_group r:(A^N^N)group)`,
    GEN_TAC THEN REWRITE_TAC[projective_special_linear_group] THEN
    DISCH_TAC THEN MATCH_MP_TAC SOLVABLE_GROUP_SOLVABLE_QUOTIENT THEN
    EXISTS_TAC
     `{ring_matrix_scalar r c:A^N^N | c |
       c IN ring_carrier r /\ ring_pow r c (dimindex(:N)) = ring_1 r}` THEN
    ASM_REWRITE_TAC[SCALAR_NORMAL_SUBGROUP_OF_SPECIAL_LINEAR_GROUP] THEN
    MATCH_MP_TAC ABELIAN_IMP_SOLVABLE_GROUP THEN
    MATCH_MP_TAC ABELIAN_GROUP_SUBGROUP_GENERATED_GEN THEN
    REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR]) in
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ (q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOLVABLE_GENERAL_LINEAR_GROUP_EQ_SPECIAL];
    DISCH_TAC THEN REWRITE_TAC[projective_general_linear_group] THEN
    MATCH_MP_TAC SOLVABLE_GROUP_QUOTIENT THEN
    ASM_REWRITE_TAC[SCALAR_NORMAL_SUBGROUP_OF_GENERAL_LINEAR_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* Triangular 2 x 2 matrices: [a b; 0 d] and [a 0; c d] are in GL_2(r) iff   *)
(* a and d are units, and in SL_2(r) iff a is a unit and d is its inverse.   *)
(* ------------------------------------------------------------------------- *)

let IN_GENERAL_LINEAR_GROUP_MAT2_UPPER = prove
 (`!r a b d:A.
        ring_mat2 a b (ring_0 r) d IN
        group_carrier(general_linear_group r) <=>
        ring_unit r a /\ b IN ring_carrier r /\ ring_unit r d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0] THEN
  ASM_CASES_TAC `(a:A) IN ring_carrier r` THENL
   [ALL_TAC; ASM_MESON_TAC[RING_UNIT_IN_CARRIER]] THEN
  ASM_CASES_TAC `(d:A) IN ring_carrier r` THENL
   [ALL_TAC; ASM_MESON_TAC[RING_UNIT_IN_CARRIER]] THEN
  ASM_CASES_TAC `(b:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL; RING_UNIT_MUL_EQ]);;

let IN_GENERAL_LINEAR_GROUP_MAT2_LOWER = prove
 (`!r a c d:A.
        ring_mat2 a (ring_0 r) c d IN
        group_carrier(general_linear_group r) <=>
        ring_unit r a /\ c IN ring_carrier r /\ ring_unit r d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM IN_GENERAL_LINEAR_GROUP_MAT2_UPPER] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0] THEN
  ASM_CASES_TAC `(c:A) IN ring_carrier r` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO]);;

let IN_SPECIAL_LINEAR_GROUP_MAT2_UPPER = prove
 (`!r a b d:A.
        ring_mat2 a b (ring_0 r) d IN
        group_carrier(special_linear_group r) <=>
        ring_unit r a /\ b IN ring_carrier r /\ d = ring_inv r a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; RING_0] THEN
  ASM_CASES_TAC `(a:A) IN ring_carrier r` THENL
   [ALL_TAC; ASM_MESON_TAC[RING_UNIT_IN_CARRIER]] THEN
  ASM_CASES_TAC `(b:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[ring_unit] THEN ASM_MESON_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL;
                 RING_MUL_RINV; RING_1]]);;

let IN_SPECIAL_LINEAR_GROUP_MAT2_LOWER = prove
 (`!r a c d:A.
        ring_mat2 a (ring_0 r) c d IN
        group_carrier(special_linear_group r) <=>
        ring_unit r a /\ c IN ring_carrier r /\ d = ring_inv r a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM IN_SPECIAL_LINEAR_GROUP_MAT2_UPPER] THEN
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; RING_0] THEN
  ASM_CASES_TAC `(c:A) IN ring_carrier r` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Products of a 2 x 2 matrix, on the left and on the right, with a diagonal *)
(* matrix [p 0; 0 q], with the unipotent matrix [1 u; 0 1] and with the Weyl *)
(* element [0 1; -1 0]; and [a 0; 0 1] [1 u; 0 1] = [1 a u; 0 1] [a 0; 0 1]. *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MUL_MAT2_DIAGONAL = prove
 (`(!r p q a b c d:A.
        p IN ring_carrier r /\ q IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r (ring_mat2 p (ring_0 r) (ring_0 r) q)
                              (ring_mat2 a b c d) =
            ring_mat2 (ring_mul r p a) (ring_mul r p b)
                      (ring_mul r q c) (ring_mul r q d)) /\
   (!r p q a b c d:A.
        p IN ring_carrier r /\ q IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r (ring_mat2 a b c d)
                              (ring_mat2 p (ring_0 r) (ring_0 r) q) =
            ring_mat2 (ring_mul r a p) (ring_mul r b q)
                      (ring_mul r c p) (ring_mul r d q))`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ; RING_MUL;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
               RING_ADD_RZERO]);;

let RING_MATRIX_MUL_MAT2_UNIPOTENT = prove
 (`(!r u a b c d:A.
        u IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r (ring_mat2 (ring_1 r) u (ring_0 r) (ring_1 r))
                              (ring_mat2 a b c d) =
            ring_mat2 (ring_add r a (ring_mul r u c))
                      (ring_add r b (ring_mul r u d)) c d) /\
   (!r u a b c d:A.
        u IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r (ring_mat2 a b c d)
                              (ring_mat2 (ring_1 r) u (ring_0 r) (ring_1 r)) =
            ring_mat2 a (ring_add r (ring_mul r a u) b)
                      c (ring_add r (ring_mul r c u) d))`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ; RING_MUL;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID;
               RING_ADD_LZERO; RING_ADD_RZERO]);;

let RING_MATRIX_MUL_MAT2_WEYL = prove
 (`(!r a b c d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 (ring_0 r) (ring_1 r) (ring_neg r (ring_1 r))
                         (ring_0 r))
              (ring_mat2 a b c d) =
            ring_mat2 c d (ring_neg r a) (ring_neg r b)) /\
   (!r a b c d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 a b c d)
              (ring_mat2 (ring_0 r) (ring_1 r) (ring_neg r (ring_1 r))
                         (ring_0 r)) =
            ring_mat2 (ring_neg r b) a (ring_neg r d) c)`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG; RING_MAT2_EQ;
               RING_MUL; RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID;
               RING_MUL_RID; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL_LNEG;
               RING_MUL_RNEG]);;

let RING_MAT2_DIAGONAL_UNIPOTENT_COMMUTE = prove
 (`!r a u:A.
        a IN ring_carrier r /\ u IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 a (ring_0 r) (ring_0 r) (ring_1 r))
              (ring_mat2 (ring_1 r) u (ring_0 r) (ring_1 r)) =
            ring_matrix_mul r
              (ring_mat2 (ring_1 r) (ring_mul r a u) (ring_0 r) (ring_1 r))
              (ring_mat2 a (ring_0 r) (ring_0 r) (ring_1 r))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ; RING_MUL;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID;
               RING_ADD_LZERO; RING_ADD_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The Weyl element [0 1; -1 0] and its inverse are in SL_2(r), and they     *)
(* conjugate the upper unipotent matrices to the lower ones.                 *)
(* ------------------------------------------------------------------------- *)

let IN_SPECIAL_LINEAR_GROUP_MAT2_WEYL = prove
 (`!(k:A ring).
        ring_mat2 (ring_0 k) (ring_1 k) (ring_neg k (ring_1 k)) (ring_0 k) IN
        group_carrier(special_linear_group k) /\
        ring_mat2 (ring_0 k) (ring_neg k (ring_1 k)) (ring_1 k) (ring_0 k) IN
        group_carrier(special_linear_group k)`,
  GEN_TAC THEN REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
  SIMP_TAC[RING_0; RING_1; RING_NEG] THEN CONJ_TAC THEN RING_TAC);;

let RING_MAT2_LOWER_UNIPOTENT_WEYL = prove
 (`!(k:A ring) u.
        u IN ring_carrier k
        ==> ring_mat2 (ring_1 k) (ring_0 k) u (ring_1 k) =
            ring_matrix_mul k
              (ring_mat2 (ring_0 k) (ring_neg k (ring_1 k))
                         (ring_1 k) (ring_0 k))
              (ring_matrix_mul k
                 (ring_mat2 (ring_1 k) (ring_neg k u) (ring_0 k) (ring_1 k))
                 (ring_mat2 (ring_0 k) (ring_1 k)
                            (ring_neg k (ring_1 k)) (ring_0 k)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG; RING_MUL;
               RING_ADD; RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID;
               RING_MUL_RID; RING_ADD_LZERO; RING_ADD_RZERO] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Bruhat normal form in SL_2(r): an upper triangular element is         *)
(* [1 a b; 0 1] [a 0; 0 1/a], and an element [a b; c d] with c a unit is     *)
(* [1 a/c; 0 1] [-1/c 0; 0 -c] [0 1; -1 0] [1 d/c; 0 1]. The LDU form: if a  *)
(* is a unit, [a b; c d] = [1 0; c/a 1] [a 0; 0 1/a] [1 b/a; 0 1].           *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_LINEAR_GROUP_MAT2_BRUHAT = prove
 (`!r a b c d:A.
        ring_mat2 a b c d IN group_carrier(special_linear_group r)
        ==> (c = ring_0 r
             ==> ring_mat2 a b c d =
                 ring_matrix_mul r
                   (ring_mat2 (ring_1 r) (ring_mul r a b)
                              (ring_0 r) (ring_1 r))
                   (ring_mat2 a (ring_0 r) (ring_0 r) (ring_inv r a))) /\
            (ring_unit r c
             ==> ring_mat2 a b c d =
                 ring_matrix_mul r
                   (ring_mat2 (ring_1 r) (ring_div r a c)
                              (ring_0 r) (ring_1 r))
                   (ring_matrix_mul r
                     (ring_mat2 (ring_neg r (ring_inv r c)) (ring_0 r)
                                (ring_0 r) (ring_neg r c))
                     (ring_matrix_mul r
                       (ring_mat2 (ring_0 r) (ring_1 r)
                                  (ring_neg r (ring_1 r)) (ring_0 r))
                       (ring_mat2 (ring_1 r) (ring_div r d c)
                                  (ring_0 r) (ring_1 r)))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_SPECIAL_LINEAR_GROUP_MAT2_UPPER]) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    SUBGOAL_THEN
     `ring_inv r a IN ring_carrier r /\
      ring_mul r a (ring_inv r a):A = ring_1 r`
    MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
    SPEC_TAC(`ring_inv r a:A`,`e:A`);
    DISCH_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_SPECIAL_LINEAR_GROUP_MAT2]) THEN
    SUBGOAL_THEN
     `ring_inv r c IN ring_carrier r /\
      ring_mul r c (ring_inv r c):A = ring_1 r`
    MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN SPEC_TAC(`ring_inv r c:A`,`e:A`)] THEN
  GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG; RING_MUL;
               RING_ADD; RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID;
               RING_MUL_RID; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL_LNEG;
               RING_MUL_RNEG; RING_NEG_NEG] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
  RING_TAC);;

let SPECIAL_LINEAR_GROUP_MAT2_LDU = prove
 (`!r a b c d:A.
        ring_mat2 a b c d IN group_carrier(special_linear_group r) /\
        ring_unit r a
        ==> ring_mat2 a b c d =
            ring_matrix_mul r
              (ring_mat2 (ring_1 r) (ring_0 r) (ring_div r c a) (ring_1 r))
              (ring_matrix_mul r
                 (ring_mat2 a (ring_0 r) (ring_0 r) (ring_inv r a))
                 (ring_mat2 (ring_1 r) (ring_div r b a)
                            (ring_0 r) (ring_1 r)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv r a IN ring_carrier r /\
    ring_mul r a (ring_inv r a):A = ring_1 r`
  MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN SPEC_TAC(`ring_inv r a:A`,`e:A`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG; RING_MUL;
               RING_ADD; RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID;
               RING_MUL_RID; RING_ADD_LZERO; RING_ADD_RZERO] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Column vectors: ring_vector r v says that the entries of v:A^N are in the *)
(* carrier of r, and so are all v$i, in the range or not                     *)
(* (RING_VECTOR_COMPONENTS). The zero vector, negation, sums, differences    *)
(* and scalar multiples, entry by entry, and the abelian group               *)
(* ring_vector_group r of the vectors over r under addition.                 *)
(* ------------------------------------------------------------------------- *)

let ring_vector = new_definition
 `ring_vector (r:A ring) (v:A^N) <=>
        !i. 1 <= i /\ i <= dimindex(:N) ==> v$i IN ring_carrier r`;;

let ring_vector_0 = new_definition
 `(ring_vector_0 (r:A ring)):A^N = lambda i. ring_0 r`;;

let ring_vector_neg = new_definition
 `(ring_vector_neg (r:A ring) (v:A^N)):A^N = lambda i. ring_neg r (v$i)`;;

let ring_vector_add = new_definition
 `(ring_vector_add (r:A ring) (v:A^N) (w:A^N)):A^N =
        lambda i. ring_add r (v$i) (w$i)`;;

let ring_vector_sub = new_definition
 `(ring_vector_sub (r:A ring) (v:A^N) (w:A^N)):A^N =
        lambda i. ring_sub r (v$i) (w$i)`;;

let ring_vector_cmul = new_definition
 `(ring_vector_cmul (r:A ring) (c:A) (v:A^N)):A^N =
        lambda i. ring_mul r c (v$i)`;;

let RING_VECTOR_COMPONENTS = prove
 (`!r (v:A^N). ring_vector r v <=> !i. v$i IN ring_carrier r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_vector] THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `i:num` THEN INDEX_INRANGE_TAC `i:num` THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[]]);;

let RING_VECTOR_0_COMPONENT = prove
 (`!r i. ((ring_vector_0 r):A^N)$i = ring_0 r`,
  REPEAT GEN_TAC THEN INDEX_INRANGE_TAC `i:num` THEN
  ASM_SIMP_TAC[ring_vector_0; LAMBDA_BETA]);;

let RING_VECTOR_NEG_COMPONENT = prove
 (`!r (v:A^N) i. (ring_vector_neg r v)$i = ring_neg r (v$i)`,
  REPEAT GEN_TAC THEN INDEX_INRANGE_TAC `i:num` THEN
  ASM_SIMP_TAC[ring_vector_neg; LAMBDA_BETA]);;

let RING_VECTOR_ADD_COMPONENT = prove
 (`!r (v:A^N) w i. (ring_vector_add r v w)$i = ring_add r (v$i) (w$i)`,
  REPEAT GEN_TAC THEN INDEX_INRANGE_TAC `i:num` THEN
  ASM_SIMP_TAC[ring_vector_add; LAMBDA_BETA]);;

let RING_VECTOR_SUB_COMPONENT = prove
 (`!r (v:A^N) w i. (ring_vector_sub r v w)$i = ring_sub r (v$i) (w$i)`,
  REPEAT GEN_TAC THEN INDEX_INRANGE_TAC `i:num` THEN
  ASM_SIMP_TAC[ring_vector_sub; LAMBDA_BETA]);;

let RING_VECTOR_CMUL_COMPONENT = prove
 (`!r c (v:A^N) i. (ring_vector_cmul r c v)$i = ring_mul r c (v$i)`,
  REPEAT GEN_TAC THEN INDEX_INRANGE_TAC `i:num` THEN
  ASM_SIMP_TAC[ring_vector_cmul; LAMBDA_BETA]);;

let RING_VECTOR_0 = prove
 (`!r:A ring. ring_vector r ((ring_vector_0 r):A^N)`,
  SIMP_TAC[ring_vector; RING_VECTOR_0_COMPONENT; RING_0]);;

let RING_VECTOR_NEG = prove
 (`!r (v:A^N). ring_vector r v ==> ring_vector r (ring_vector_neg r v)`,
  SIMP_TAC[ring_vector; RING_VECTOR_NEG_COMPONENT; RING_NEG]);;

let RING_VECTOR_ADD = prove
 (`!r (v:A^N) w.
        ring_vector r v /\ ring_vector r w
        ==> ring_vector r (ring_vector_add r v w)`,
  SIMP_TAC[ring_vector; RING_VECTOR_ADD_COMPONENT; RING_ADD]);;

let RING_VECTOR_SUB = prove
 (`!r (v:A^N) w.
        ring_vector r v /\ ring_vector r w
        ==> ring_vector r (ring_vector_sub r v w)`,
  SIMP_TAC[ring_vector; RING_VECTOR_SUB_COMPONENT; RING_SUB]);;

let RING_VECTOR_CMUL = prove
 (`!r c (v:A^N).
        c IN ring_carrier r /\ ring_vector r v
        ==> ring_vector r (ring_vector_cmul r c v)`,
  SIMP_TAC[ring_vector; RING_VECTOR_CMUL_COMPONENT; RING_MUL]);;

let RING_VECTOR_SUB_ADD_NEG = prove
 (`!r (v:A^N) w.
        ring_vector_sub r v w = ring_vector_add r v (ring_vector_neg r w)`,
  SIMP_TAC[CART_EQ; RING_VECTOR_SUB_COMPONENT; RING_VECTOR_ADD_COMPONENT;
           RING_VECTOR_NEG_COMPONENT; ring_sub]);;

let RING_VECTOR_SUB_EQ_0 = prove
 (`!r (v:A^N) w.
        ring_vector r v /\ ring_vector r w
        ==> (ring_vector_sub r v w = ring_vector_0 r <=> v = w)`,
  SIMP_TAC[RING_VECTOR_COMPONENTS; CART_EQ_FULL; RING_VECTOR_SUB_COMPONENT;
           RING_VECTOR_0_COMPONENT; RING_SUB_EQ_0]);;

let ring_vector_group = new_definition
 `(ring_vector_group (r:A ring)):(A^N)group =
        group({v | ring_vector r v},
              ring_vector_0 r,ring_vector_neg r,ring_vector_add r)`;;

let RING_VECTOR_GROUP = prove
 (`(!r:A ring. group_carrier(ring_vector_group r:(A^N)group) =
               {v | ring_vector r v}) /\
   (!r:A ring. group_id(ring_vector_group r:(A^N)group) =
               ring_vector_0 r) /\
   (!r:A ring. group_inv(ring_vector_group r:(A^N)group) =
               ring_vector_neg r) /\
   (!r:A ring. group_mul(ring_vector_group r:(A^N)group) =
               ring_vector_add r)`,
  REWRITE_TAC[AND_FORALL_THM] THEN GEN_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl ring_vector_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM ring_vector_group] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; ring_vector; ring_vector_0; ring_vector_neg;
                ring_vector_add] THEN
    SIMP_TAC[LAMBDA_BETA; CART_EQ; RING_0; RING_NEG; RING_ADD;
             RING_ADD_ASSOC; RING_ADD_LZERO; RING_ADD_RZERO;
             RING_ADD_LNEG; RING_ADD_RNEG];
    SIMP_TAC[group_carrier; group_id; group_inv; group_mul]]);;

let ABELIAN_RING_VECTOR_GROUP = prove
 (`!r:A ring. abelian_group(ring_vector_group r:(A^N)group)`,
  REWRITE_TAC[abelian_group; RING_VECTOR_GROUP; IN_ELIM_THM; ring_vector] THEN
  SIMP_TAC[CART_EQ; RING_VECTOR_ADD_COMPONENT] THEN MESON_TAC[RING_ADD_SYM]);;

let RING_VECTOR_GROUP_SUM_COMPONENT = prove
 (`!r s (f:K->A^N) k.
        FINITE s /\ (!i. i IN s ==> ring_vector r (f i))
        ==> (group_sum (ring_vector_group r) s f)$k =
            ring_sum r s (\i. (f i)$k)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [SIMP_TAC[GROUP_SUM_CLAUSES_EXISTS; RING_SUM_CLAUSES; RING_VECTOR_GROUP;
             RING_VECTOR_0_COMPONENT];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `s:K->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `f:K->A^N` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN INDEX_INRANGE_TAC `k:num` THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; ABELIAN_RING_VECTOR_GROUP;
               FINITE_RESTRICT; RING_SUM_CLAUSES] THEN
  REWRITE_TAC[RING_VECTOR_GROUP; IN_ELIM_THM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
  ASM_SIMP_TAC[ring_vector; RING_VECTOR_ADD_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* The product ring_matrix_vector_mul r m v of a matrix and a column vector. *)
(* It is additive in m and in v and commutes with scalar multiples, and      *)
(* GL_N(r) acts by it on the vectors over r.                                 *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_vector_mul = new_definition
 `(ring_matrix_vector_mul (r:A ring) (m:A^N^M) (v:A^N)):A^M =
        lambda i. ring_sum r (1..dimindex(:N))
                           (\j. ring_mul r (m$i$j) (v$j))`;;

let RING_MATRIX_VECTOR_MUL_COMPONENT = prove
 (`!r (m:A^N^M) (v:A^N) i.
        (ring_matrix_vector_mul r m v)$i =
        ring_sum r (1..dimindex(:N)) (\j. ring_mul r (m$i$j) (v$j))`,
  REPEAT GEN_TAC THEN INDEX_INRANGE_TAC `i:num` THEN
  ASM_SIMP_TAC[ring_matrix_vector_mul; LAMBDA_BETA]);;

let RING_MATRIX_VECTOR_MUL = prove
 (`!r (m:A^N^M) (v:A^N). ring_vector r (ring_matrix_vector_mul r m v)`,
  SIMP_TAC[ring_vector; RING_MATRIX_VECTOR_MUL_COMPONENT; RING_SUM]);;

let RING_MATRIX_VECTOR_MUL_LID = prove
 (`!r (v:A^N).
        ring_vector r v ==> ring_matrix_vector_mul r (ring_matrix_1 r) v = v`,
  REWRITE_TAC[ring_vector] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_vector_mul; ring_matrix_1;
                        LAMBDA_BETA; RING_SUM_DELTA_MUL; IN_NUMSEG]);;

let RING_MATRIX_VECTOR_MUL_ASSOC = prove
 (`!r (m1:A^N^M) (m2:A^P^N) (v:A^P).
        ring_matrix r m1 /\ ring_matrix r m2 /\ ring_vector r v
        ==> ring_matrix_vector_mul r m1 (ring_matrix_vector_mul r m2 v) =
            ring_matrix_vector_mul r (ring_matrix_mul r m1 m2) v`,
  REWRITE_TAC[ring_matrix; ring_vector] THEN REPEAT STRIP_TAC THEN
  RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_vector_mul; ring_matrix_mul;
                    LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[GSYM RING_SUM_LMUL; GSYM RING_SUM_RMUL; FINITE_NUMSEG;
                        IN_NUMSEG; RING_MUL; RING_MUL_ASSOC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM RING_SUM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL]);;

let RING_MATRIX_VECTOR_MUL_RZERO = prove
 (`!r (m:A^N^M).
        ring_matrix r m
        ==> ring_matrix_vector_mul r m (ring_vector_0 r) = ring_vector_0 r`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_VECTOR_0_COMPONENT;
           RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_NUMSEG; RING_VECTOR_0_COMPONENT; RING_MUL_RZERO]);;

let RING_MATRIX_VECTOR_MUL_LZERO = prove
 (`!r (v:A^N).
        ring_vector r v
        ==> ring_matrix_vector_mul r (ring_matrix_0 r:A^N^M) v =
            ring_vector_0 r`,
  REWRITE_TAC[ring_vector] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_vector_mul; ring_vector_0;
                        RING_MATRIX_0_COMPONENT; LAMBDA_BETA; RING_MUL_LZERO;
                        RING_SUM_0; IN_NUMSEG]);;

let RING_MATRIX_VECTOR_MUL_RNEG = prove
 (`!r (m:A^N^M) v.
        ring_matrix r m /\ ring_vector r v
        ==> ring_matrix_vector_mul r m (ring_vector_neg r v) =
            ring_vector_neg r (ring_matrix_vector_mul r m v)`,
  REWRITE_TAC[ring_matrix; ring_vector] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_vector_mul; ring_vector_neg;
                        LAMBDA_BETA; GSYM RING_SUM_NEG; FINITE_NUMSEG;
                        IN_NUMSEG; RING_MUL; RING_MUL_RNEG]);;

let RING_MATRIX_VECTOR_MUL_LNEG = prove
 (`!r (m:A^N^M) v.
        ring_matrix r m /\ ring_vector r v
        ==> ring_matrix_vector_mul r (ring_matrix_neg r m) v =
            ring_vector_neg r (ring_matrix_vector_mul r m v)`,
  REWRITE_TAC[ring_matrix; ring_vector] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_vector_mul; ring_vector_neg;
                        ring_matrix_neg; LAMBDA_BETA; GSYM RING_SUM_NEG;
                        FINITE_NUMSEG; IN_NUMSEG; RING_MUL; RING_MUL_LNEG]);;

let RING_MATRIX_VECTOR_MUL_ADD_LDISTRIB = prove
 (`!r (m:A^N^M) v w.
        ring_matrix r m /\ ring_vector r v /\ ring_vector r w
        ==> ring_matrix_vector_mul r m (ring_vector_add r v w) =
            ring_vector_add r (ring_matrix_vector_mul r m v)
                              (ring_matrix_vector_mul r m w)`,
  REWRITE_TAC[ring_matrix; ring_vector] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_vector_mul; ring_vector_add;
                        LAMBDA_BETA; GSYM RING_SUM_ADD; FINITE_NUMSEG;
                        IN_NUMSEG; RING_MUL; RING_ADD_LDISTRIB]);;

let RING_MATRIX_VECTOR_MUL_ADD_RDISTRIB = prove
 (`!r (m1:A^N^M) m2 v.
        ring_matrix r m1 /\ ring_matrix r m2 /\ ring_vector r v
        ==> ring_matrix_vector_mul r (ring_matrix_add r m1 m2) v =
            ring_vector_add r (ring_matrix_vector_mul r m1 v)
                              (ring_matrix_vector_mul r m2 v)`,
  REWRITE_TAC[ring_matrix; ring_vector] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_vector_mul; ring_vector_add;
                        ring_matrix_add; LAMBDA_BETA; GSYM RING_SUM_ADD;
                        FINITE_NUMSEG; IN_NUMSEG; RING_MUL;
                        RING_ADD_RDISTRIB]);;

let RING_MATRIX_VECTOR_MUL_SUB_LDISTRIB = prove
 (`!r (m:A^N^M) v w.
        ring_matrix r m /\ ring_vector r v /\ ring_vector r w
        ==> ring_matrix_vector_mul r m (ring_vector_sub r v w) =
            ring_vector_sub r (ring_matrix_vector_mul r m v)
                              (ring_matrix_vector_mul r m w)`,
  SIMP_TAC[RING_VECTOR_SUB_ADD_NEG; RING_MATRIX_VECTOR_MUL_ADD_LDISTRIB;
           RING_VECTOR_NEG; RING_MATRIX_VECTOR_MUL_RNEG]);;

let RING_MATRIX_VECTOR_MUL_SUB_RDISTRIB = prove
 (`!r (m1:A^N^M) m2 v.
        ring_matrix r m1 /\ ring_matrix r m2 /\ ring_vector r v
        ==> ring_matrix_vector_mul r (ring_matrix_sub r m1 m2) v =
            ring_vector_sub r (ring_matrix_vector_mul r m1 v)
                              (ring_matrix_vector_mul r m2 v)`,
  SIMP_TAC[RING_VECTOR_SUB_ADD_NEG; RING_MATRIX_SUB_ADD_NEG;
           RING_MATRIX_VECTOR_MUL_ADD_RDISTRIB; RING_MATRIX_NEG;
           RING_MATRIX_VECTOR_MUL_LNEG]);;

let RING_MATRIX_VECTOR_MUL_RMUL = prove
 (`!r (m:A^N^M) c v.
        ring_matrix r m /\ c IN ring_carrier r /\ ring_vector r v
        ==> ring_matrix_vector_mul r m (ring_vector_cmul r c v) =
            ring_vector_cmul r c (ring_matrix_vector_mul r m v)`,
  REWRITE_TAC[ring_matrix; ring_vector] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_vector_mul; ring_vector_cmul;
                        LAMBDA_BETA; GSYM RING_SUM_LMUL; FINITE_NUMSEG;
                        IN_NUMSEG; RING_MUL;
                        RING_RULE `ring_mul (r:A ring) x (ring_mul r c y) =
                                   ring_mul r c (ring_mul r x y)`]);;

let RING_MATRIX_VECTOR_LMUL = prove
 (`!r c (m:A^N^M) v.
        c IN ring_carrier r /\ ring_matrix r m /\ ring_vector r v
        ==> ring_matrix_vector_mul r (ring_matrix_cmul r c m) v =
            ring_vector_cmul r c (ring_matrix_vector_mul r m v)`,
  REWRITE_TAC[ring_matrix; ring_vector] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_vector_mul; ring_vector_cmul;
                        ring_matrix_cmul; LAMBDA_BETA; GSYM RING_SUM_LMUL;
                        FINITE_NUMSEG; IN_NUMSEG; RING_MUL; RING_MUL_ASSOC]);;

let RING_MATRIX_VECTOR_MUL_SCALAR = prove
 (`!r c (v:A^N).
        c IN ring_carrier r /\ ring_vector r v
        ==> ring_matrix_vector_mul r (ring_matrix_scalar r c) v =
            ring_vector_cmul r c v`,
  SIMP_TAC[RING_MATRIX_SCALAR_CMUL; RING_MATRIX_VECTOR_LMUL; RING_MATRIX_1;
           RING_MATRIX_VECTOR_MUL_LID]);;

let RING_MATRIX_VECTOR_MUL_NONZERO = prove
 (`!r (m:A^N^N) v.
        ring_matrix r m /\ ring_unit r (ring_matrix_det r m) /\
        ring_vector r v /\ ~(v = ring_vector_0 r)
        ==> ~(ring_matrix_vector_mul r m v = ring_vector_0 r)`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~(v:A^N = ring_vector_0 r)` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_matrix_inv r (m:A^N^N)`; `m:A^N^N`;
                 `v:A^N`] (GSYM RING_MATRIX_VECTOR_MUL_ASSOC)) THEN
  ASM_SIMP_TAC[RING_MATRIX_INV; RING_MATRIX_MUL_LINV;
               RING_MATRIX_VECTOR_MUL_LID; RING_MATRIX_VECTOR_MUL_RZERO]);;

let RING_MATRIX_VECTOR_MUL_POW = prove
 (`!r (m:A^N^N) n v.
        ring_matrix r m /\ ring_vector r v
        ==> ring_matrix_vector_mul r (ring_matrix_pow r m n) v =
            ITER n (ring_matrix_vector_mul r m) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[ITER; ring_matrix_pow; RING_MATRIX_POW;
               RING_MATRIX_VECTOR_MUL_LID;
               GSYM RING_MATRIX_VECTOR_MUL_ASSOC]);;

let GROUP_ACTION_GENERAL_LINEAR_GROUP = prove
 (`!r:A ring.
        group_action (general_linear_group r:(A^N^N)group)
                     {v:A^N | ring_vector r v} (ring_matrix_vector_mul r)`,
  REWRITE_TAC[group_action; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_VECTOR_MUL; RING_MATRIX_VECTOR_MUL_LID;
           GSYM RING_MATRIX_VECTOR_MUL_ASSOC]);;

let IMAGE_RING_MATRIX_VECTOR_MUL_GENERAL_LINEAR_GROUP = prove
 (`!(K:A ring) (g:A^N^N).
        g IN group_carrier(general_linear_group K)
        ==> IMAGE (ring_matrix_vector_mul K g)
                  (group_carrier(ring_vector_group K)) =
            group_carrier(ring_vector_group K)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_VECTOR_GROUP] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
              RING_MATRIX_VECTOR_MUL] THEN
  X_GEN_TAC `v:A^N` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC `ring_matrix_vector_mul K
               (group_inv (general_linear_group K) g) (v:A^N)` THEN
  REWRITE_TAC[RING_MATRIX_VECTOR_MUL] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC GROUP_ACTION_RINV THEN
  EXISTS_TAC `{v:A^N | ring_vector K v}` THEN
  ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;

let RING_MATRIX_VECTOR_MUL_LCANCEL = prove
 (`!(K:A ring) (g:A^N^N) v w.
        g IN group_carrier(general_linear_group K) /\
        ring_vector K v /\ ring_vector K w
        ==> (ring_matrix_vector_mul K g v = ring_matrix_vector_mul K g w <=>
             v = w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`v:A^N`,`x:A^N`; `w:A^N`,`y:A^N`]
   (ISPECL [`general_linear_group K:(A^N^N)group`;
            `{v:A^N | ring_vector K v}`;
            `ring_matrix_vector_mul K:A^N^N->A^N->A^N`]
           GROUP_ACTION_INJECTIVE)) THEN
  ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;

(* On a set s of vectors that is closed under differences, a matrix that     *)
(* sends no nonzero vector of s to zero is injective.                        *)
let RING_MATRIX_VECTOR_MUL_KERNEL_INJECTIVE = prove
 (`!r (m:A^N^M) s.
        ring_matrix r m /\
        (!v. v IN s ==> ring_vector r v) /\
        (!v w. v IN s /\ w IN s ==> ring_vector_sub r v w IN s) /\
        (!v. v IN s /\ ring_matrix_vector_mul r m v = ring_vector_0 r
             ==> v = ring_vector_0 r)
        ==> !v w. v IN s /\ w IN s /\
                  ring_matrix_vector_mul r m v = ring_matrix_vector_mul r m w
                  ==> v = w`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_vector_sub r (v:A^N) w`) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SUB_LDISTRIB; RING_VECTOR_SUB_EQ_0;
               RING_MATRIX_VECTOR_MUL]);;

let IMAGE_RING_MATRIX_VECTOR_MUL_1 = prove
 (`!(K:A ring) (L:A^N->bool).
        L SUBSET group_carrier(ring_vector_group K)
        ==> IMAGE (ring_matrix_vector_mul K (ring_matrix_1 K)) L = L`,
  REWRITE_TAC[RING_VECTOR_GROUP; SUBSET; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(SET_RULE
   `(!x:A^N. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_LID]);;

let IMAGE_RING_MATRIX_VECTOR_MUL_MUL = prove
 (`!(K:A ring) (g:A^N^M) (g':A^P^N) L.
        ring_matrix K g /\ ring_matrix K g' /\
        L SUBSET group_carrier(ring_vector_group K)
        ==> IMAGE (ring_matrix_vector_mul K g)
                  (IMAGE (ring_matrix_vector_mul K g') L) =
            IMAGE (ring_matrix_vector_mul K (ring_matrix_mul K g g')) L`,
  REWRITE_TAC[RING_VECTOR_GROUP; SUBSET; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC IMAGE_EQ THEN
  ASM_SIMP_TAC[o_THM; GSYM RING_MATRIX_VECTOR_MUL_ASSOC]);;

let RING_MATRIX_VECTOR_MUL_MAT2 = prove
 (`!(K:A ring) a b c d (v:A^2).
        a IN ring_carrier K /\ b IN ring_carrier K /\
        c IN ring_carrier K /\ d IN ring_carrier K /\ ring_vector K v
        ==> ring_matrix_vector_mul K (ring_mat2 a b c d) v =
            (lambda i. if i = 1
                       then ring_add K (ring_mul K a (v$1))
                                       (ring_mul K b (v$2))
                       else ring_add K (ring_mul K c (v$1))
                                       (ring_mul K d (v$2))):A^2`,
  REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_2] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2] THEN
  SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_SUM_NUMSEG_2; RING_MUL; RING_MAT2_COMPONENT]);;

let RING_MATRIX_VECTOR_MUL_COMPONENTS_2 = prove
 (`!(a:R ring) (M:R^2^2) (x:R^2).
        ring_matrix a M /\ ring_vector a x
        ==> ring_matrix_vector_mul a M x$1 =
            ring_add a (ring_mul a (M$1$1) (x$1))
                       (ring_mul a (M$1$2) (x$2)) /\
            ring_matrix_vector_mul a M x$2 =
            ring_add a (ring_mul a (M$2$1) (x$1))
                       (ring_mul a (M$2$2) (x$2))`,
  REWRITE_TAC[ring_matrix; ring_vector; DIMINDEX_2; FORALL_2;
              FORALL_2_2] THEN
  REPEAT STRIP_TAC THEN
  SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2] THEN
  ASM_SIMP_TAC[RING_SUM_NUMSEG_2; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The standard basis: ring_vector_basis r j has 1 at j and 0 elsewhere. The *)
(* columns of a matrix are the images of the basis vectors, a matrix is      *)
(* determined by them, and every vector is the sum of its coordinates times  *)
(* the basis vectors. In terms of the basis vectors e_i, a matrix with the   *)
(* single entry c at (i,j) takes v to (c v_j) e_i, the transvection T_ij(c)  *)
(* takes v to v + (c v_j) e_i, and a diagonal matrix takes e_j to d_j e_j.   *)
(* ------------------------------------------------------------------------- *)

let ring_vector_basis = new_definition
 `(ring_vector_basis (r:A ring) j):A^N =
        lambda i. if i = j then ring_1 r else ring_0 r`;;

let RING_VECTOR_BASIS_COMPONENT = prove
 (`!(r:A ring) j i.
        1 <= i /\ i <= dimindex(:N)
        ==> (ring_vector_basis r j:A^N)$i =
            if i = j then ring_1 r else ring_0 r`,
  SIMP_TAC[ring_vector_basis; LAMBDA_BETA]);;

let RING_VECTOR_BASIS = prove
 (`!(r:A ring) j. ring_vector r (ring_vector_basis r j:A^N)`,
  SIMP_TAC[ring_vector; RING_VECTOR_BASIS_COMPONENT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

let RING_VECTOR_BASIS_EQ = prove
 (`!r i j.
        ~trivial_ring r /\ 1 <= i /\ i <= dimindex(:N)
        ==> (ring_vector_basis r i:A^N = ring_vector_basis r j <=> i = j)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\v:A^N. v$i`) THEN
  ASM_SIMP_TAC[RING_VECTOR_BASIS_COMPONENT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[TRIVIAL_RING_10]);;

let RING_MATRIX_VECTOR_MUL_BASIS = prove
 (`!r (m:A^N^M) i j.
        ring_matrix r m /\ 1 <= j /\ j <= dimindex(:N)
        ==> (ring_matrix_vector_mul r m (ring_vector_basis r j))$i = m$i$j`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  INDEX_INRANGE_TAC `i:num` THEN
  ASM RING_SUM_SIMP_TAC[ring_matrix_vector_mul; ring_vector_basis; LAMBDA_BETA;
                        RING_SUM_DELTA_MUL; IN_NUMSEG]);;

let RING_MATRIX_EQ_VECTOR_MUL_BASIS = prove
 (`!r (m:A^N^M) m'.
        ring_matrix r m /\ ring_matrix r m' /\
        (!j. 1 <= j /\ j <= dimindex(:N)
             ==> ring_matrix_vector_mul r m (ring_vector_basis r j) =
                 ring_matrix_vector_mul r m' (ring_vector_basis r j))
        ==> m = m'`,
  REPEAT STRIP_TAC THEN SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\v:A^M. v$i`) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS]);;

let RING_MATRIX_VECTOR_MUL_BASIS_COLUMN = prove
 (`!r (m:A^N^M) j.
        ring_matrix r m /\ 1 <= j /\ j <= dimindex(:N)
        ==> ring_matrix_vector_mul r m (ring_vector_basis r j) =
            lambda i. m$i$j`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_VECTOR_MUL_BASIS]);;

let RING_VECTOR_MATRIX_ROW = prove
 (`!r (m:A^N^M) i. ring_matrix r m ==> ring_vector r (m$i)`,
  SIMP_TAC[RING_MATRIX_COMPONENTS; RING_VECTOR_COMPONENTS]);;

let RING_VECTOR_MATRIX_COLUMN = prove
 (`!r (m:A^N^M) c.
        ring_matrix r m ==> ring_vector r ((lambda i. m$i$c):A^M)`,
  SIMP_TAC[RING_MATRIX_COMPONENTS; ring_vector; LAMBDA_BETA]);;

let RING_VECTOR_BASIS_DOT = prove
 (`!r (w:A^N) i.
        ring_vector r w /\ 1 <= i /\ i <= dimindex(:N)
        ==> ring_sum r (1..dimindex(:N))
             (\k. ring_mul r ((ring_vector_basis r i:A^N)$k) (w$k)) =
            w$i`,
  REWRITE_TAC[ring_vector] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[ring_vector_basis; LAMBDA_BETA; COND_RAND; COND_RATOR;
                        RING_MUL_LZERO; RING_MUL_LID; RING_SUM_DELTA_GEN;
                        IN_NUMSEG]);;

let RING_VECTOR_BASIS_EXPANSION = prove
 (`!r (v:A^N).
        ring_vector r v
        ==> group_sum (ring_vector_group r) (1..dimindex(:N))
             (\i. ring_vector_cmul r (v$i) (ring_vector_basis r i)) = v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ring_vector]) THEN
  ASM_SIMP_TAC[CART_EQ; RING_VECTOR_GROUP_SUM_COMPONENT; FINITE_NUMSEG;
               IN_NUMSEG; RING_VECTOR_CMUL; RING_VECTOR_BASIS] THEN
  ASM RING_SUM_SIMP_TAC[ring_vector_cmul; ring_vector_basis; LAMBDA_BETA;
                        COND_RAND; COND_RATOR; RING_MUL_RZERO; RING_MUL_RID;
                        RING_SUM_DELTA_GEN; IN_NUMSEG]);;

let RING_MATRIX_VECTOR_MUL_SINGLE = prove
 (`!r i j (c:A) (v:A^N).
        ring_vector r v /\ c IN ring_carrier r /\
        1 <= j /\ j <= dimindex(:N)
        ==> ring_matrix_vector_mul r (ring_matrix_single r i j c:A^N^M) v =
            ring_vector_cmul r (ring_mul r c (v$j)) (ring_vector_basis r i)`,
  REWRITE_TAC[ring_vector] THEN REPEAT STRIP_TAC THEN
  ASM RING_SUM_SIMP_TAC[CART_EQ; ring_matrix_vector_mul; ring_vector_cmul;
                        ring_vector_basis; ring_matrix_single;
                        LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM RING_SUM_SIMP_TAC[COND_RAND; COND_RATOR; RING_MUL_LZERO; RING_MUL_RZERO;
                        RING_MUL_RID; RING_SUM_DELTA_GEN; RING_SUM_0;
                        IN_NUMSEG; RING_MUL]);;

let RING_MATRIX_VECTOR_MUL_TRANSVECTION = prove
 (`!r i j (c:A) (v:A^N).
        ring_vector r v /\ c IN ring_carrier r /\ ~(i = j) /\
        1 <= j /\ j <= dimindex(:N)
        ==> ring_matrix_vector_mul r (ring_matrix_transvection r i j c) v =
            ring_vector_add r v
             (ring_vector_cmul r (ring_mul r c (v$j))
                                 (ring_vector_basis r i))`,
  SIMP_TAC[RING_MATRIX_TRANSVECTION_ADD; RING_MATRIX_VECTOR_MUL_ADD_RDISTRIB;
           RING_MATRIX_1; RING_MATRIX_SINGLE; RING_MATRIX_VECTOR_MUL_LID;
           RING_MATRIX_VECTOR_MUL_SINGLE]);;

let RING_MATRIX_VECTOR_MUL_DIAGONAL_BASIS = prove
 (`!r (d:num->A) j.
        (!i. 1 <= i /\ i <= dimindex(:N) ==> d i IN ring_carrier r) /\
        1 <= j /\ j <= dimindex(:N)
        ==> ring_matrix_vector_mul r (ring_matrix_diagonal r d:A^N^N)
                                     (ring_vector_basis r j) =
            ring_vector_cmul r (d j) (ring_vector_basis r j)`,
  SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS_COLUMN; RING_MATRIX_DIAGONAL; CART_EQ;
           LAMBDA_BETA; RING_MATRIX_DIAGONAL_COMPONENT;
           RING_VECTOR_CMUL_COMPONENT; RING_VECTOR_BASIS_COMPONENT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO]);;

(* The matrix with given columns w 1, ..., w M takes e_j to w j. With it: a  *)
(* square matrix is in GL_N(r) iff its product with the vectors over r       *)
(* reaches every vector over r.                                              *)
let RING_MATRIX_LAMBDA_COLUMNS = prove
 (`!r (w:num->A^N).
        (!j. 1 <= j /\ j <= dimindex(:M) ==> ring_vector r (w j))
        ==> ring_matrix r ((lambda i j. (w j)$i):A^M^N) /\
            !j. 1 <= j /\ j <= dimindex(:M)
                ==> ring_matrix_vector_mul r ((lambda i j. (w j)$i):A^M^N)
                                             (ring_vector_basis r j) = w j`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
    ASM_SIMP_TAC[ring_matrix; LAMBDA_BETA];
    SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS_COLUMN; CART_EQ; LAMBDA_BETA]]);;

let IN_GENERAL_LINEAR_GROUP_SURJECTIVE = prove
 (`!r (m:A^N^N).
        m IN group_carrier(general_linear_group r) <=>
        ring_matrix r m /\
        !w. ring_vector r w
            ==> ?v. ring_vector r v /\ ring_matrix_vector_mul r m v = w`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC(MATCH_MP
      IMAGE_RING_MATRIX_VECTOR_MUL_GENERAL_LINEAR_GROUP th)) THEN
    ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP; RING_VECTOR_GROUP] THEN
    SET_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INVERTIBLE] THEN
    FIRST_X_ASSUM(MP_TAC o GEN `j:num` o SPEC `ring_vector_basis r j:A^N`) THEN
    REWRITE_TAC[RING_VECTOR_BASIS; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->A^N` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(lambda i j. (w j:A^N)$i):A^N^N` THEN
    MP_TAC(ISPECL [`r:A ring`; `w:num->A^N`]
     (INST_TYPE [`:N`,`:M`] RING_MATRIX_LAMBDA_COLUMNS)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_EQ_VECTOR_MUL_BASIS THEN
    EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_1; RING_MATRIX_VECTOR_MUL_LID;
                 RING_VECTOR_BASIS; GSYM RING_MATRIX_VECTOR_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* Eigenvalues over a field: the determinant of a square matrix is 0 iff the *)
(* matrix sends some nonzero vector to zero (RING_MATRIX_DET_EQ_0), so c is  *)
(* an eigenvalue of m iff det(m - c) = 0, that is, iff c is a zero of the    *)
(* characteristic polynomial (RING_MATRIX_EIGENVALUE_CHARPOLY), whose value  *)
(* at c is det(c - m) over any ring; for 2 x 2 matrices the characteristic   *)
(* polynomial is x^2 - (tr m) x + det m.                                     *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_DET_EQ_0 = prove
 (`!r (m:A^N^N).
        field r /\ ring_matrix r m
        ==> (ring_matrix_det r m = ring_0 r <=>
             ?v. ring_vector r v /\ ~(v = ring_vector_0 r) /\
                 ring_matrix_vector_mul r m v = ring_vector_0 r)`,
  REWRITE_TAC[ring_matrix; ring_matrix_det] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_DET_EQ_0_COLUMNS; FINITE_NUMSEG; IN_NUMSEG] THEN
  SIMP_TAC[CART_EQ; ring_vector; RING_MATRIX_VECTOR_MUL_COMPONENT;
           RING_VECTOR_0_COMPONENT] THEN
  REWRITE_TAC[TAUT `p /\ ~q <=> ~(p ==> q)`; GSYM NOT_FORALL_THM] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:num->A` (REPEAT_TCL CONJUNCTS_THEN
      ASSUME_TAC)) THEN
    EXISTS_TAC `(lambda j. c j):A^N` THEN ASM RING_SUM_SIMP_TAC[LAMBDA_BETA];
    DISCH_THEN(X_CHOOSE_THEN `v:A^N` (REPEAT_TCL CONJUNCTS_THEN
      ASSUME_TAC)) THEN
    EXISTS_TAC `\j. (v:A^N)$j` THEN ASM_REWRITE_TAC[]]);;

let RING_MATRIX_EIGENVALUE_DET = prove
 (`!(r:A ring) (Y:A^N^N) (c:A).
        field r /\ ring_matrix r Y /\ c IN ring_carrier r
        ==> (ring_matrix_det r
               (ring_matrix_add r (ring_matrix_scalar r (ring_neg r c)) Y) =
             ring_0 r <=>
             ?w. ring_vector r w /\ ~(w = ring_vector_0 r) /\
                 ring_matrix_vector_mul r Y w = ring_vector_cmul r c w)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_EQ_0; RING_MATRIX_ADD; RING_MATRIX_SCALAR;
               RING_NEG] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `w:A^N` THEN
  ASM_CASES_TAC `ring_vector r (w:A^N)` THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ADD_RDISTRIB; RING_MATRIX_SCALAR;
               RING_NEG; RING_MATRIX_VECTOR_MUL_SCALAR] THEN
  MP_TAC(ISPECL [`r:A ring`; `Y:A^N^N`; `w:A^N`] RING_MATRIX_VECTOR_MUL) THEN
  UNDISCH_TAC `ring_vector r (w:A^N)` THEN
  REWRITE_TAC[ring_vector] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[CART_EQ; RING_VECTOR_ADD_COMPONENT; RING_VECTOR_CMUL_COMPONENT;
               RING_VECTOR_0_COMPONENT;
               RING_RULE `ring_add r (ring_mul r (ring_neg r c) x) y =
                          ring_0 r <=> y:A = ring_mul r c x`]);;

let RING_MATRIX_CHARPOLY_EVAL = prove
 (`!r (m:A^N^N) c.
        ring_matrix r m /\ c IN ring_carrier r
        ==> poly_eval r (ring_matrix_charpoly r m) c =
            ring_matrix_det r (ring_matrix_sub r (ring_matrix_scalar r c) m)`,
  REWRITE_TAC[ring_matrix; ring_matrix_charpoly; ring_matrix_det] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_CHARPOLY_EVAL; FINITE_NUMSEG; IN_NUMSEG] THEN
  MATCH_MP_TAC RING_DET_EQ THEN
  SIMP_TAC[IN_NUMSEG; RING_MATRIX_SUB_COMPONENT;
           RING_MATRIX_SCALAR_COMPONENT]);;

let RING_MATRIX_EIGENVALUE_CHARPOLY = prove
 (`!r (m:A^N^N) c.
        field r /\ ring_matrix r m /\ c IN ring_carrier r
        ==> (poly_eval r (ring_matrix_charpoly r m) c = ring_0 r <=>
             ?v. ring_vector r v /\ ~(v = ring_vector_0 r) /\
                 ring_matrix_vector_mul r m v = ring_vector_cmul r c v)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_CHARPOLY_EVAL; RING_MATRIX_DET_EQ_0;
               RING_MATRIX_SUB; RING_MATRIX_SCALAR] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `v:A^N` THEN
  ASM_CASES_TAC `ring_vector r (v:A^N)` THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SUB_RDISTRIB; RING_MATRIX_SCALAR;
               RING_MATRIX_VECTOR_MUL_SCALAR; RING_VECTOR_SUB_EQ_0;
               RING_VECTOR_CMUL; RING_MATRIX_VECTOR_MUL] THEN
  MESON_TAC[]);;

let RING_MATRIX_EIGENVECTOR_CHARPOLY_2 = prove
 (`!(r:A ring) (W:A^2^2) (a:A).
        field r /\ ring_matrix r W /\ a IN ring_carrier r
        ==> ((?w. ring_vector r w /\ ~(w = ring_vector_0 r) /\
                  ring_matrix_vector_mul r W w = ring_vector_cmul r a w) <=>
             ring_add r
               (ring_sub r (ring_mul r a a)
                  (ring_mul r (ring_matrix_trace r W) a))
               (ring_matrix_det r W) = ring_0 r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `W:A^2^2`; `a:A`] RING_MATRIX_EIGENVALUE_DET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`;
    `ring_matrix_add r (ring_matrix_scalar r (ring_neg r a)) (W:A^2^2)`]
    RING_MATRIX_TRACE_DET_2) THEN
  MP_TAC(ISPECL [`r:A ring`; `W:A^2^2`] RING_MATRIX_TRACE_DET_2) THEN
  ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_SCALAR; RING_NEG] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MATRIX_SCALAR_COMPONENT;
           DIMINDEX_2; ARITH] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  MATCH_MP_TAC(MESON[] `(x:A) = y ==> (x = z <=> y = z)`) THEN
  RING_TAC);;
