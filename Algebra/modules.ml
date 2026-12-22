(* ========================================================================= *)
(* Modules over commutative rings.                                           *)
(*                                                                           *)
(* A module over a ring r:A ring is a pair (G,e):B group#(A->B->B) of an     *)
(* abelian group G, whose group operation is the addition of the module, and *)
(* a scalar multiplication e, with e a x for a IN ring_carrier r and         *)
(* x IN group_carrier G. The predicate is module r (G,e); the constructions  *)
(* return such pairs, and Library/grouptheory.ml applies directly to their   *)
(* groups.                                                                   *)
(*                                                                           *)
(* A module stands in a statement either as an explicit pair (G,e) or as a   *)
(* variable M, with FST M for its group and SND M for its scalars, and a     *)
(* theorem in one form does not match a goal in the other. The definitions   *)
(* are made for a variable M; the theorems X_PAIR (MODULE_PAIR,              *)
(* SUBMODULE_PAIR, ...) are the definitions at an explicit pair. The laws of *)
(* a single module are stated for a pair, constructions and statements about *)
(* several modules mostly for variables; where a theorem X about pairs is    *)
(* also needed for variables, that form is X_GEN. MODULE_VAR_RULE and        *)
(* MODULE_PAIR_RULE convert a theorem from one form to the other, and in a   *)
(* proof REWRITE_TAC[FORALL_PAIR_THM; FST; SND] turns a goal about variables *)
(* into one about pairs.                                                     *)
(*                                                                           *)
(* MODULE_ASM_SIMP_TAC simplifies with the laws of each module r M among the *)
(* assumptions (MODULE_DEEP_ASM_SIMP_TAC with side conditions simplified to  *)
(* a greater depth), MODULE_NORM_TAC normalizes identities in a module, and  *)
(* ISOMORPHIC_MODULE_TRANS_TAC is TRANS_TAC for isomorphic_module.           *)
(*                                                                           *)
(* Contents: submodules, spans and quotient modules; homomorphisms and the   *)
(* isomorphism theorems (FIRST_MODULE_ISOMORPHISM_THEOREM); products, direct *)
(* sums and free modules (FREE_MODULE_UNIVERSAL); bilinear maps; exact       *)
(* sequences; finitely generated modules, annihilators and cyclic modules;   *)
(* independence and bases (MODULE_ISOMORPHISM_FREE_MODULE_BASIS); Hom and    *)
(* the dual module; Noetherian modules; the determinant trick and Nakayama's *)
(* lemma (MODULE_NAKAYAMA); torsion; restriction of scalars, and M/jM as a   *)
(* module over r/j.                                                          *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/permutations.ml";;
needs "Library/symmetric_group.ml";;

(* ------------------------------------------------------------------------- *)
(* The module predicate. The definition is made for a variable M, so that it *)
(* unfolds at every module, whether it is written as a pair or not.          *)
(* MODULE_PAIR is the definition at an explicit pair (G,e): the form for a   *)
(* single rewrite, for MATCH_MP and for the first order provers, which do    *)
(* not reduce FST (G,e) and SND (G,e) as REWRITE_TAC and SIMP_TAC do. The    *)
(* other notions are defined in the same way, most of them with such a       *)
(* theorem X_PAIR. The OCaml binding of the definition is module_def, since  *)
(* "module" is an OCaml keyword. The predicate depends on the scalars only   *)
(* through their values on the carriers.                                     *)
(* ------------------------------------------------------------------------- *)

let module_def = new_definition
 `module (r:A ring) (M:B group#(A->B->B)) <=>
        abelian_group(FST M) /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
               ==> SND M a x IN group_carrier(FST M)) /\
        (!a x y. a IN ring_carrier r /\
                 x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                 ==> SND M a (group_mul (FST M) x y) =
                     group_mul (FST M) (SND M a x) (SND M a y)) /\
        (!a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                 x IN group_carrier(FST M)
                 ==> SND M (ring_add r a b) x =
                     group_mul (FST M) (SND M a x) (SND M b x)) /\
        (!a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                 x IN group_carrier(FST M)
                 ==> SND M (ring_mul r a b) x = SND M a (SND M b x)) /\
        (!x. x IN group_carrier(FST M) ==> SND M (ring_1 r) x = x)`;;

let MODULE_PAIR = prove
 (`!r G (e:A->B->B).
        module r (G,e) <=>
        abelian_group G /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier G
               ==> e a x IN group_carrier G) /\
        (!a x y. a IN ring_carrier r /\
                 x IN group_carrier G /\ y IN group_carrier G
                 ==> e a (group_mul G x y) = group_mul G (e a x) (e a y)) /\
        (!a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                 x IN group_carrier G
                 ==> e (ring_add r a b) x = group_mul G (e a x) (e b x)) /\
        (!a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                 x IN group_carrier G
                 ==> e (ring_mul r a b) x = e a (e b x)) /\
        (!x. x IN group_carrier G ==> e (ring_1 r) x = x)`,
  REWRITE_TAC[module_def]);;

let MODULE_IMP_ABELIAN_GROUP = prove
 (`!r (G:B group) (e:A->B->B). module r (G,e) ==> abelian_group G`,
  SIMP_TAC[module_def]);;

let MODULE_IMP_ABELIAN_GROUP_GEN = prove
 (`!r (M:B group#(A->B->B)). module r M ==> abelian_group(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; MODULE_IMP_ABELIAN_GROUP]);;

(* The condition that the group is abelian follows from the other laws: the  *)
(* two distributive laws applied to (1 + 1) (x + y) give x + y = y + x. So a *)
(* pair is a module as soon as the scalars act as the five laws say.         *)
let MODULE_ALT = prove
 (`!r (M:B group#(A->B->B)).
        module r M <=>
        (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
               ==> SND M a x IN group_carrier(FST M)) /\
        (!a x y. a IN ring_carrier r /\
                 x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                 ==> SND M a (group_mul (FST M) x y) =
                     group_mul (FST M) (SND M a x) (SND M a y)) /\
        (!a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                 x IN group_carrier(FST M)
                 ==> SND M (ring_add r a b) x =
                     group_mul (FST M) (SND M a x) (SND M b x)) /\
        (!a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                 x IN group_carrier(FST M)
                 ==> SND M (ring_mul r a b) x = SND M a (SND M b x)) /\
        (!x. x IN group_carrier(FST M) ==> SND M (ring_1 r) x = x)`,
  REWRITE_TAC[FORALL_PAIR_THM; module_def; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[abelian_group] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  ABBREV_TAC `two:A = ring_add r (ring_1 r) (ring_1 r)` THEN
  SUBGOAL_THEN `(two:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "two" THEN SIMP_TAC[RING_ADD; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:B. z IN group_carrier G ==> (e:A->B->B) two z = group_mul G z z`
  ASSUME_TAC THENL
   [EXPAND_TAC "two" THEN ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G x y) (group_mul G x y):B =
    group_mul G (group_mul G x x) (group_mul G y y)`
  MP_TAC THENL [ASM_MESON_TAC[GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `x:B`; `y:B`]
   (GROUP_RULE
     `!G x y:A.
        x IN group_carrier G /\ y IN group_carrier G
        ==> (group_mul G (group_mul G x y) (group_mul G x y) =
             group_mul G (group_mul G x x) (group_mul G y y) <=>
             group_mul G x y = group_mul G y x)`)) THEN
  ASM_SIMP_TAC[]);;

let MODULE_EQ = prove
 (`!r G (e:A->B->B) e'.
        (!a x. a IN ring_carrier r /\ x IN group_carrier G ==> e a x = e' a x)
        ==> (module r (G,e) <=> module r (G,e'))`,
  SUBGOAL_THEN
   `!r G (e:A->B->B) e'.
        (!a x. a IN ring_carrier r /\ x IN group_carrier G ==> e' a x = e a x)
        ==> module r (G,e) ==> module r (G,e')`
   (fun th -> MESON_TAC[th]) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[module_def] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; RING_ADD; RING_MUL; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* Conversion between the two forms of a statement. MODULE_VAR_RULE th       *)
(* replaces each pair (G,e) of variables that has the type of a module and   *)
(* whose components are universally quantified at the front of th by one     *)
(* variable (M, N, P, ...), with FST M for G and SND M for e, and folds      *)
(* (FST M,SND M) to M; of two pairs that share a component only the first is *)
(* replaced. MODULE_PAIR_RULE th replaces each variable of the type of a     *)
(* module that is universally quantified at the front of th by a pair        *)
(* ((G,e), (G',e'), ...) and reduces FST (G,e) and SND (G,e). In both, a new *)
(* variable stands in the quantifier prefix where the variable it replaces   *)
(* stood, and the other variables keep their order.                          *)
(* ------------------------------------------------------------------------- *)

let MODULE_VAR_RULE,MODULE_PAIR_RULE =
  let is_module_type ty =
    match ty with
      Tyapp("prod",[Tyapp("group",[b]);
                    Tyapp("fun",[_; Tyapp("fun",[b1; b2])])]) ->
        b1 = b && b2 = b
    | _ -> false in
  let names_of tms = map (fst o dest_var) tms in
  let var_rule th =
    let avs,bod = strip_forall(concl th) in
    let is_module_pair tm =
      is_pair tm && is_module_type(type_of tm) &&
      (let g,e = dest_pair tm in mem g avs && mem e avs) &&
      free_in tm bod in
    let key p =
      let g,e = dest_pair p in
      let i = index g avs and j = index e avs in
      min i j,max i j in
    let rec disjoint used ps =
      match ps with
        [] -> []
      | p::rest ->
          let g,e = dest_pair p in
          if mem g used || mem e used then disjoint used rest
          else p::disjoint (g::e::used) rest in
    let pairs =
      disjoint [] (sort (fun p q -> key p < key q)
                        (setify(find_terms is_module_pair bod))) in
    if pairs = [] then th else
    let olds = flat(map (fun p -> let g,e = dest_pair p in [g; e]) pairs) in
    let rec fresh used i =
      let n = if i < 4 then el i ["M"; "N"; "P"; "Q"]
              else "M"^string_of_int(i - 3) in
      if mem n used then fresh used (i + 1) else n in
    let rec variables_for used ps =
      match ps with
        [] -> []
      | p::rest ->
          let n = fresh used 0 in
          mk_var(n,type_of p)::variables_for (n::used) rest in
    let ms = variables_for
              (names_of(subtract (variables(concl th)) olds)) pairs in
    let th' =
      PURE_REWRITE_RULE[PAIR]
       (INST (flat(map2 (fun p m ->
                let g,e = dest_pair p in
                [mk_icomb(`FST:X#Y->X`,m),g; mk_icomb(`SND:X#Y->Y`,m),e])
              pairs ms))
             (SPECL avs th)) in
    let rec prefix vs =
      match vs with
        [] -> []
      | v::rest ->
          try let p,m = find (fun (p,m) -> let g,e = dest_pair p in
                                           v = g || v = e) (zip pairs ms) in
              let g,e = dest_pair p in
              if mem (if v = g then e else g) rest then m::prefix rest
              else prefix rest
          with Failure _ -> v::prefix rest in
    GENL (prefix avs) th'
  and pair_rule th =
    let avs = fst(strip_forall(concl th)) in
    let ms = filter (is_module_type o type_of) avs in
    if ms = [] then th else
    let rec fresh used s =
      if mem ("G"^s) used || mem ("e"^s) used then fresh used (s^"'")
      else s in
    let rec pairs_for used ms =
      match ms with
        [] -> []
      | m::rest ->
          let s = fresh used "" in
          let tys = snd(dest_type(type_of m)) in
          (mk_var("G"^s,el 0 tys),mk_var("e"^s,el 1 tys))::
          pairs_for (("G"^s)::("e"^s)::used) rest in
    let ges = pairs_for (names_of(subtract (variables(concl th)) ms)) ms in
    let th' =
      PURE_REWRITE_RULE[FST; SND]
       (INST (map2 (fun m (g,e) -> mk_pair(g,e),m) ms ges) (SPECL avs th)) in
    GENL (flat(map (fun v -> try let g,e = assoc v (zip ms ges) in [g; e]
                             with Failure _ -> [v]) avs)) th' in
  var_rule,pair_rule;;

(* ------------------------------------------------------------------------- *)
(* Basic algebra: the laws of a module and their first consequences. As in   *)
(* GROUP_HOMOMORPHISM_MUL, the hypothesis module r (G,e) is separated out,   *)
(* so that MATCH_MP with it gives rewrites that SIMP_TAC can use (r and G do *)
(* not in general occur in the left-hand sides). The forms with the suffix   *)
(* _GEN are for a module M that is not written as a pair.                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_SMUL = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a x. a IN ring_carrier r /\ x IN group_carrier G
                  ==> e a x IN group_carrier G`,
  SIMP_TAC[module_def]);;

let MODULE_SMUL_MUL = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a x y. a IN ring_carrier r /\
                    x IN group_carrier G /\ y IN group_carrier G
                    ==> e a (group_mul G x y) = group_mul G (e a x) (e a y)`,
  SIMP_TAC[module_def]);;

let MODULE_ADD_SMUL = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                    x IN group_carrier G
                    ==> e (ring_add r a b) x = group_mul G (e a x) (e b x)`,
  SIMP_TAC[module_def]);;

let MODULE_MUL_SMUL = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                    x IN group_carrier G
                    ==> e (ring_mul r a b) x = e a (e b x)`,
  SIMP_TAC[module_def]);;

let MODULE_1_SMUL = prove
 (`!r G (e:A->B->B).
        module r (G,e) ==> !x. x IN group_carrier G ==> e (ring_1 r) x = x`,
  SIMP_TAC[module_def]);;

let MODULE_0_SMUL = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !x. x IN group_carrier G ==> e (ring_0 r) x = group_id G`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_LID_UNIQUE THEN
  EXISTS_TAC `(e:A->B->B) (ring_0 r) x` THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; GSYM(MATCH_MP MODULE_ADD_SMUL th);
                 RING_0; RING_ADD_LZERO]));;

let MODULE_SMUL_ID = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a. a IN ring_carrier r ==> e a (group_id G) = group_id G`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_LID_UNIQUE THEN
  EXISTS_TAC `(e:A->B->B) a (group_id G)` THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; GSYM(MATCH_MP MODULE_SMUL_MUL th);
                 GROUP_ID; GROUP_MUL_LID]));;

let MODULE_NEG_SMUL = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a x. a IN ring_carrier r /\ x IN group_carrier G
                  ==> e (ring_neg r a) x = group_inv G (e a x)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC GROUP_RINV_UNIQUE THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; GSYM(MATCH_MP MODULE_ADD_SMUL th);
                 MATCH_MP MODULE_0_SMUL th; RING_NEG; RING_ADD_LNEG]));;

let MODULE_SMUL_INV = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a x. a IN ring_carrier r /\ x IN group_carrier G
                  ==> e a (group_inv G x) = group_inv G (e a x)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC GROUP_RINV_UNIQUE THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; GSYM(MATCH_MP MODULE_SMUL_MUL th);
                 MATCH_MP MODULE_SMUL_ID th; GROUP_INV; GROUP_MUL_LINV]));;

let MODULE_SUB_SMUL = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                    x IN group_carrier G
                    ==> e (ring_sub r a b) x = group_div G (e a x) (e b x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub; group_div] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL th; MATCH_MP MODULE_NEG_SMUL th;
                 RING_NEG]));;

let MODULE_SMUL_DIV = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a x y. a IN ring_carrier r /\
                    x IN group_carrier G /\ y IN group_carrier G
                    ==> e a (group_div G x y) = group_div G (e a x) (e a y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_div] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_MUL th; MATCH_MP MODULE_SMUL_INV th;
                 GROUP_INV]));;

let GROUP_HOMOMORPHISM_MODULE_SMUL = prove
 (`!r G (e:A->B->B) a.
        module r (G,e) /\ a IN ring_carrier r
        ==> group_homomorphism (G,G) (e a)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; MATCH_MP MODULE_SMUL_MUL th]));;

let GROUP_ISOMORPHISM_MODULE_SMUL_UNIT = prove
 (`!r G (e:A->B->B) u.
        module r (G,e) /\ ring_unit r u ==> group_isomorphism (G,G) (e u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_isomorphism] THEN
  EXISTS_TAC `(e:A->B->B) (ring_inv r u)` THEN
  REWRITE_TAC[group_isomorphisms] THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier r /\ ring_inv r u IN ring_carrier r /\
    ring_mul r (ring_inv r u) u = ring_1 r /\
    ring_mul r u (ring_inv r u) = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit; RING_INV; RING_MUL_LINV; RING_MUL_RINV];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_PAIR]) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_mul r (ring_inv r u) u) x` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_mul r u (ring_inv r u)) x` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]]);;

let GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT = prove
 (`!r G (e:A->B->B) x.
        module r (G,e) /\ x IN group_carrier G
        ==> group_homomorphism (ring_additive_group r,G) (\a. e a x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
              RING_ADDITIVE_GROUP] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; MATCH_MP MODULE_ADD_SMUL th]));;

let MODULE_SMUL_SMUL_SYM = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                    x IN group_carrier G
                    ==> e a (e b x) = e b (e a x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th)]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[RING_MUL_SYM]);;

let MODULE_SMUL_GEN = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> !a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                  ==> SND M a x IN group_carrier(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; MODULE_SMUL]);;

let MODULE_SMUL_MUL_GEN = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> !a x y. a IN ring_carrier r /\
                    x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                    ==> SND M a (group_mul (FST M) x y) =
                        group_mul (FST M) (SND M a x) (SND M a y)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; MODULE_SMUL_MUL]);;

let MODULE_MUL_SMUL_GEN = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> !a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                    x IN group_carrier(FST M)
                    ==> SND M (ring_mul r a b) x = SND M a (SND M b x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; MODULE_MUL_SMUL]);;

let MODULE_1_SMUL_GEN = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> !x. x IN group_carrier(FST M) ==> SND M (ring_1 r) x = x`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; MODULE_1_SMUL]);;

let MODULE_ADD_SMUL_GEN = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> !a b x. a IN ring_carrier r /\ b IN ring_carrier r /\
                    x IN group_carrier(FST M)
                    ==> SND M (ring_add r a b) x =
                        group_mul (FST M) (SND M a x) (SND M b x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; MODULE_ADD_SMUL]);;

let MODULE_0_SMUL_GEN = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> !x. x IN group_carrier(FST M)
                ==> SND M (ring_0 r) x = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; MODULE_0_SMUL]);;

let MODULE_SMUL_ID_GEN = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> !a. a IN ring_carrier r
                ==> SND M a (group_id(FST M)) = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; MODULE_SMUL_ID]);;

let MODULE_NEG_SMUL_GEN = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> !a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                  ==> SND M (ring_neg r a) x = group_inv (FST M) (SND M a x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; MODULE_NEG_SMUL]);;

let MODULE_SMUL_INV_GEN = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> !a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                  ==> SND M a (group_inv (FST M) x) =
                      group_inv (FST M) (SND M a x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; MODULE_SMUL_INV]);;

let MODULE_TRIVIAL_RING_CARRIER = prove
 (`!(r:A ring) (M:B group#(A->B->B)).
        module r M /\ trivial_ring r ==> trivial_group(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; TRIVIAL_RING_10; trivial_group] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_SING] THEN
  X_GEN_TAC `x:B` THEN EQ_TAC THENL
   [DISCH_TAC THEN TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_1 r) x` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_MESON_TAC[MODULE_1_SMUL];
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MODULE_0_SMUL]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID]]);;

(* ------------------------------------------------------------------------- *)
(* Powers, integer multiples and finite sums. In the notation of             *)
(* Library/grouptheory.ml the multiple n x of an element is group_pow G x n, *)
(* and a finite sum is group_sum G k f.                                      *)
(* ------------------------------------------------------------------------- *)

let MODULE_SMUL_POW = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a x n. a IN ring_carrier r /\ x IN group_carrier G
                    ==> e a (group_pow G x n) = group_pow G (e a x) n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `a:A`]
        GROUP_HOMOMORPHISM_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]));;

let MODULE_SMUL_ZPOW = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !a x n. a IN ring_carrier r /\ x IN group_carrier G
                    ==> e a (group_zpow G x n) = group_zpow G (e a x) n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `a:A`]
        GROUP_HOMOMORPHISM_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW th]));;

let MODULE_OF_NUM_SMUL = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !n x. x IN group_carrier G
                  ==> e (ring_of_num r n) x = group_pow G x n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [FIRST_ASSUM(fun th ->
      SIMP_TAC[ring_of_num; group_pow; MATCH_MP MODULE_0_SMUL th]);
    REWRITE_TAC[ring_of_num; ADD1] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL th; MATCH_MP MODULE_1_SMUL th;
                   RING_OF_NUM; RING_1; GROUP_POW_ADD; GROUP_POW_1])]);;

let MODULE_GROUP_POW_RING_CHAR = prove
 (`!r (M:B group#(A->B->B)) x.
        module r M /\ x IN group_carrier(FST M)
        ==> group_pow (FST M) x (ring_char r) = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`ring_char(r:A ring)`; `x:B`]
    (MATCH_MP MODULE_OF_NUM_SMUL
      (ASSUME `module (r:A ring) (G:B group,e:A->B->B)`))) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_CHAR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL
    (ASSUME `module (r:A ring) (G:B group,e:A->B->B)`)) THEN
  ASM_REWRITE_TAC[]);;

let MODULE_OF_INT_SMUL = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> !n x. x IN group_carrier G
                  ==> e (ring_of_int r n) x = group_zpow G x n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[FORALL_INT_CASES; RING_OF_INT_CASES; GROUP_ZPOW_POW] THEN
  FIRST_ASSUM(fun th ->
    SIMP_TAC[MATCH_MP MODULE_NEG_SMUL th; MATCH_MP MODULE_OF_NUM_SMUL th;
             RING_OF_NUM]));;

let MODULE_RING_SUM_SMUL = prove
 (`!r G (e:A->B->B) k (f:K->A) x.
        module r (G,e) /\ FINITE k /\
        (!i. i IN k ==> f i IN ring_carrier r) /\ x IN group_carrier G
        ==> e (ring_sum r k f) x = group_sum G k (\i. e (f i) x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p ==> q ==> r ==> s <=> r ==> p ==> q ==> s`] THEN
  DISCH_TAC THEN SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_CLAUSES; GROUP_SUM_EQ_ID; NOT_IN_EMPTY] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_0_SMUL th]);
    MAP_EVERY X_GEN_TAC [`i:K`; `k:K->bool`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_SUM;
      ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT;
      MATCH_MP MODULE_SMUL th; MATCH_MP MODULE_ADD_SMUL th])]);;

let MODULE_SMUL_GROUP_SUM = prove
 (`!r G (e:A->B->B) a k (f:K->B).
        module r (G,e) /\ a IN ring_carrier r /\
        FINITE {i | i IN k /\ ~(f i = group_id G)} /\
        (!i. i IN k ==> f i IN group_carrier G)
        ==> e a (group_sum G k f) = group_sum G k (\i. e a (f i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:B group`; `G:B group`; `(e:A->B->B) a`; `k:K->bool`;
                 `f:K->B`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP; GROUP_HOMOMORPHISM_MODULE_SMUL]);;

let MODULE_GROUP_SUM_SMUL_ADD = prove
 (`!r G (e:A->B->B) s c d.
        module r (G,e) /\ FINITE s /\ s SUBSET group_carrier G /\
        (!z. z IN s ==> c z IN ring_carrier r /\ d z IN ring_carrier r)
        ==> group_sum G s (\z. e (ring_add r (c z) (d z)) z) =
            group_mul G (group_sum G s (\z. e (c z) z))
                        (group_sum G s (\z. e (d z) z))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum G s (\z. group_mul G ((e:A->B->B) (c z) z) (e (d z) z))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SMT_TAC[MODULE_ADD_SMUL; SUBSET];
    MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP; MODULE_SMUL; SUBSET]]);;

let MODULE_GROUP_SUM_DELTA = prove
 (`!(r:A ring) G (e:A->B->B) s y.
        module r (G,e) /\ s SUBSET group_carrier G /\ y IN s
        ==> group_sum G s (\z. e (if z = y then ring_1 r else ring_0 r) z) =
            y`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  TRANS_TAC EQ_TRANS
   `group_sum G s (\z:B. if z = y then y else group_id G)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    BETA_TAC THEN COND_CASES_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL th;
                                       MATCH_MP MODULE_0_SMUL th]);
    ASM_SIMP_TAC[GROUP_SUM_DELTA]]);;

let MODULE_ITER_SMUL = prove
 (`!r G (e:A->B->B) a x.
        module r (G,e) /\ a IN ring_carrier r /\ x IN group_carrier G
        ==> !n. ITER n (e a) x = e (ring_pow r a n) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ITER; ring_pow] THENL
   [ASM_MESON_TAC[MODULE_1_SMUL];
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th; RING_POW])]);;

(* ------------------------------------------------------------------------- *)
(* Abelian groups as modules over the integers. The abelian groups are       *)
(* exactly the modules over the integers, with integer powers as the only    *)
(* possible scalar multiplication: zmodule G is the abelian group G as a     *)
(* module over the integers. A module over the integers that n kills is,     *)
(* with the same scalars, a module over integer_mod_ring n.                  *)
(* ------------------------------------------------------------------------- *)

let zmodule = new_definition
 `zmodule (G:A group) = (G,\n x. group_zpow G x n)`;;

let ZMODULE = prove
 (`(!G:A group. FST(zmodule G) = G) /\
   (!G:A group. SND(zmodule G) = \n x. group_zpow G x n)`,
  REWRITE_TAC[zmodule]);;

let MODULE_ZMODULE = prove
 (`!G:A group. module integer_ring (zmodule G) <=> abelian_group G`,
  GEN_TAC THEN REWRITE_TAC[zmodule] THEN EQ_TAC THENL
   [MATCH_ACCEPT_TAC MODULE_IMP_ABELIAN_GROUP; DISCH_TAC] THEN
  REWRITE_TAC[module_def; INTEGER_RING; IN_UNIV] THEN
  ASM_SIMP_TAC[GROUP_ZPOW; GROUP_ZPOW_ADD; ABELIAN_GROUP_MUL_ZPOW;
               GROUP_ZPOW_1] THEN
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [INT_MUL_SYM] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_MUL]);;

let MODULE_INTEGER_RING_UNIQUE = prove
 (`!G (e:int->B->B).
        module integer_ring (G,e)
        ==> !n x. x IN group_carrier G ==> e n x = group_zpow G x n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`n:int`; `x:B`] o
              MATCH_MP MODULE_OF_INT_SMUL) THEN
  ASM_REWRITE_TAC[INTEGER_RING_OF_INT; I_THM]);;

let MODULE_INTEGER_RING = prove
 (`!G (e:int->B->B).
        module integer_ring (G,e) <=>
        abelian_group G /\
        !n x. x IN group_carrier G ==> e n x = group_zpow G x n`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [MESON_TAC[MODULE_IMP_ABELIAN_GROUP; MODULE_INTEGER_RING_UNIQUE];
    STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `G:B group`; `e:int->B->B`;
                   `\n x. group_zpow (G:B group) x n`] MODULE_EQ) THEN
    ASM_SIMP_TAC[GSYM zmodule; MODULE_ZMODULE]]);;

let MODULE_INTEGER_MOD_RING_KILLED = prove
 (`!n (M:B group#(int->B->B)).
        module integer_ring M /\
        (!x. x IN group_carrier(FST M) ==> SND M (&n) x = group_id(FST M))
        ==> module (integer_mod_ring n) M`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `G:B group`; `e:int->B->B`] THEN
  ASM_CASES_TAC `n = 0` THEN ASM_SIMP_TAC[INTEGER_MOD_RING_TRIVIAL] THEN
  REWRITE_TAC[MODULE_INTEGER_RING] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c x. x IN group_carrier G
          ==> group_zpow G x (c rem &n) = group_zpow (G:B group) x c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
     [GSYM(SPECL [`c:int`; `&n:int`] INT_DIVISION_SIMP)] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV) [INT_MUL_SYM] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
      can (find_term ((=) `group_id(G:B group)`)) (concl th))) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_ZPOW_ID; GROUP_ZPOW; GROUP_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[module_def; INTEGER_MOD_RING_CLAUSES] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW_ADD;
               GROUP_ZPOW_1] THEN
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [INT_MUL_SYM] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_MUL]);;

(* ------------------------------------------------------------------------- *)
(* A ring as a module over itself, and an algebra as a module over its base  *)
(* ring. ring_module r is the additive group of r with ring_mul r as the     *)
(* scalars. For a ring homomorphism h from k to l, algebra_module (k,l) h is *)
(* the additive group of l with the scalars \a x. ring_mul l (h a) x. The    *)
(* definition does not use k: the pair (k,l) is an argument as it is in      *)
(* ring_homomorphism (k,l) h.                                                *)
(* ------------------------------------------------------------------------- *)

let ring_module = new_definition
 `ring_module (r:A ring) = (ring_additive_group r,ring_mul r)`;;

let MODULE_RING_MODULE = prove
 (`!r:A ring. module r (ring_module r)`,
  REWRITE_TAC[ring_module; module_def; ABELIAN_RING_ADDITIVE_GROUP;
              RING_ADDITIVE_GROUP] THEN
  SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB; RING_ADD_RDISTRIB; RING_MUL_ASSOC;
           RING_MUL_LID]);;

let RING_MODULE = prove
 (`(!r:A ring. group_carrier(FST(ring_module r)) = ring_carrier r) /\
   (!r:A ring. group_id(FST(ring_module r)) = ring_0 r) /\
   (!r:A ring. group_inv(FST(ring_module r)) = ring_neg r) /\
   (!r:A ring. group_mul(FST(ring_module r)) = ring_add r) /\
   (!r:A ring. SND(ring_module r) = ring_mul r)`,
  REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP]);;

let FST_RING_MODULE = prove
 (`!r:A ring. FST(ring_module r) = ring_additive_group r`,
  REWRITE_TAC[ring_module]);;

let RING_MODULE_INTEGER_RING = prove
 (`ring_module integer_ring = zmodule integer_group`,
  REWRITE_TAC[ring_module; zmodule; PAIR_EQ] THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP; INTEGER_GROUP; INTEGER_RING];
    REWRITE_TAC[FUN_EQ_THM; GROUP_ZPOW_INTEGER_GROUP; INTEGER_RING]]);;

let algebra_module = new_definition
 `algebra_module (k:A ring,l:B ring) (h:A->B) =
        (ring_additive_group l,\a x. ring_mul l (h a) x)`;;

let MODULE_ALGEBRA_MODULE = prove
 (`!k l (h:A->B).
        ring_homomorphism(k,l) h ==> module k (algebra_module (k,l) h)`,
  REWRITE_TAC[ring_homomorphism; algebra_module; module_def;
              ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP;
              SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB; RING_ADD_RDISTRIB; RING_MUL_ASSOC;
           RING_MUL_LID]);;

let ALGEBRA_MODULE = prove
 (`(!(r:A ring) (s:C ring) (h:A->C).
        group_carrier(FST(algebra_module (r,s) h)) = ring_carrier s) /\
   (!(r:A ring) (s:C ring) (h:A->C).
        group_id(FST(algebra_module (r,s) h)) = ring_0 s) /\
   (!(r:A ring) (s:C ring) (h:A->C).
        group_inv(FST(algebra_module (r,s) h)) = ring_neg s) /\
   (!(r:A ring) (s:C ring) (h:A->C).
        group_mul(FST(algebra_module (r,s) h)) = ring_add s) /\
   (!(r:A ring) (s:C ring) (h:A->C).
        SND(algebra_module (r,s) h) = \a x. ring_mul s (h a) x)`,
  REWRITE_TAC[algebra_module; RING_ADDITIVE_GROUP]);;

let FST_ALGEBRA_MODULE = prove
 (`!(r:A ring) (s:C ring) (h:A->C).
        FST(algebra_module (r,s) h) = ring_additive_group s`,
  REWRITE_TAC[algebra_module]);;

let ALGEBRA_MODULE_ID = prove
 (`!r:A ring. algebra_module (r,r) (\x. x) = ring_module r`,
  REWRITE_TAC[algebra_module; ring_module; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Restriction of scalars. restrict_scalars h M is M with a acting as h a;   *)
(* along a ring homomorphism h from r to s it makes a module over s a module *)
(* over r. The restriction of ring_module s is the algebra module of h. In   *)
(* particular the integers modulo n, with their multiplication as the        *)
(* scalars, are a module over the integers.                                  *)
(* ------------------------------------------------------------------------- *)

let restrict_scalars = new_definition
 `restrict_scalars (h:A->C) (M:B group#(C->B->B)) = (FST M,\a. SND M (h a))`;;

let RESTRICT_SCALARS = prove
 (`!(h:A->C) (M:B group#(C->B->B)).
        FST(restrict_scalars h M) = FST M /\
        SND(restrict_scalars h M) = (\a. SND M (h a))`,
  REWRITE_TAC[restrict_scalars]);;

let RESTRICT_SCALARS_PAIR = prove
 (`!(h:A->C) (G:B group) (e:C->B->B).
        restrict_scalars h (G,e) = (G,\a. e (h a))`,
  REWRITE_TAC[restrict_scalars]);;

let MODULE_RESTRICT_SCALARS = prove
 (`!r r' (h:A->C) G (e:C->B->B).
        ring_homomorphism(r,r') h /\ module r' (G,e)
        ==> module r (G,\a. e (h a))`,
  REWRITE_TAC[ring_homomorphism; module_def; SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[]);;

let MODULE_RESTRICT_SCALARS_GEN = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)).
        ring_homomorphism(r,s) h /\ module s M
        ==> module r (restrict_scalars h M)`,
  REWRITE_TAC[FORALL_PAIR_THM; RESTRICT_SCALARS_PAIR] THEN
  MESON_TAC[MODULE_RESTRICT_SCALARS]);;

let RESTRICT_SCALARS_ID = prove
 (`(!M:B group#(A->B->B). restrict_scalars (\a. a) M = M) /\
   (!M:B group#(A->B->B). restrict_scalars I M = M)`,
  REWRITE_TAC[restrict_scalars; I_THM; ETA_AX]);;

let RESTRICT_SCALARS_COMPOSE = prove
 (`!(h:A->C) (k:C->D) (M:B group#(D->B->B)).
        restrict_scalars h (restrict_scalars k M) =
        restrict_scalars (k o h) M`,
  REWRITE_TAC[restrict_scalars; o_THM]);;

let RESTRICT_SCALARS_RING_MODULE = prove
 (`!(r:A ring) (s:C ring) (h:A->C).
        restrict_scalars h (ring_module s) = algebra_module (r,s) h`,
  REWRITE_TAC[restrict_scalars; ring_module; algebra_module; ETA_AX]);;

let RESTRICT_SCALARS_ALGEBRA_MODULE = prove
 (`!(r:A ring) (s:C ring) (t:D ring) (h:A->C) (k:C->D).
        restrict_scalars h (algebra_module (s,t) k) =
        algebra_module (r,t) (k o h)`,
  REWRITE_TAC[restrict_scalars; algebra_module; o_THM]);;

let MODULE_INTEGER_RING_RING_MODULE_INTEGER_MOD_RING = prove
 (`!n. module integer_ring (ring_module(integer_mod_ring n))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `integer_mod_ring n`;
                 `ring_of_int(integer_mod_ring n)`;
                 `ring_additive_group(integer_mod_ring n)`;
                 `ring_mul(integer_mod_ring n)`] MODULE_RESTRICT_SCALARS) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
              RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[ring_module; PAIR_EQ; INTEGER_MOD_RING_CLAUSES; FUN_EQ_THM] THEN
  REPEAT GEN_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Simplification with the laws of the modules in the assumptions.           *)
(* MODULE_ASM_SIMP_TAC ths is ASM_SIMP_TAC with the basic lemmas             *)
(* instantiated to each assumption module r M, so that it also serves goals  *)
(* that involve more than one module. Here M may be an explicit pair (G,e),  *)
(* a variable or any other term: the lemmas are instantiated with FST M and  *)
(* SND M, which are reduced when M is a pair. The instances are              *)
(* beta-reduced, since constructed modules have lambda-terms as e.           *)
(* ------------------------------------------------------------------------- *)

let MODULE_ASM_SIMP_TAC =
  let rules =
   [MODULE_SMUL; MODULE_SMUL_MUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL;
    MODULE_1_SMUL; MODULE_0_SMUL; MODULE_SMUL_ID; MODULE_NEG_SMUL;
    MODULE_SMUL_INV; MODULE_SUB_SMUL; MODULE_SMUL_DIV; MODULE_SMUL_POW;
    MODULE_SMUL_ZPOW; MODULE_OF_NUM_SMUL; MODULE_OF_INT_SMUL] in
  let is_module th =
    try let c,args = strip_comb(concl th) in
        fst(dest_const c) = "module" && length args = 2
    with Failure _ -> false in
  let inst th rule =
    let r = rand(rator(concl th)) and m = rand(concl th) in
    let fm = mk_icomb(`FST:X#Y->X`,m) and sm = mk_icomb(`SND:X#Y->Y`,m) in
    BETA_RULE(PURE_REWRITE_RULE[FST; SND]
     (MP (ISPECL [r; fm; sm] rule)
         (GEN_REWRITE_RULE RAND_CONV [GSYM PAIR] th))) in
  fun ths ->
    ASSUM_LIST(fun asl ->
      let masl = filter is_module asl in
      ASM_SIMP_TAC(ths @ flat(map (fun th ->
        mapfilter (inst th) rules) masl)));;

(* ------------------------------------------------------------------------- *)
(* Normalization of identities in a module. MODULE_NORM_TAC ths simplifies   *)
(* with the laws of each module r M among the assumptions: scalar products   *)
(* are split into nested single scalars, which are sorted, and sums are put  *)
(* into AC normal form. Extra rewrites are given in ths.                     *)
(* MODULE_PLAIN_DEEP_ASM_SIMP_TAC ths is ASM_SIMP_TAC with side conditions   *)
(* simplified to depth 12 rather than 3; it has no module laws of its own.   *)
(*                                                                           *)
(* Both use module_deep_ss, which is basic_ss without the satisfy prover.    *)
(* That prover instantiates the variables of a conditional rewrite that do   *)
(* not occur in its left-hand side with facts from the context, a search     *)
(* that can explode at depth 12, and the proofs that use these tactics do    *)
(* not need it.                                                              *)
(* ------------------------------------------------------------------------- *)

let module_deep_ss =
  let drop_provers(Simpset(net,prover,_,rewmaker)) =
    Simpset(net,prover,[],rewmaker) in
  fun thl -> drop_provers(basic_ss thl);;

let MODULE_NORM_TAC =
  let rules =
   [MODULE_SMUL; MODULE_SMUL_MUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL;
    MODULE_1_SMUL; MODULE_0_SMUL; MODULE_SMUL_ID; MODULE_NEG_SMUL;
    MODULE_SMUL_INV; MODULE_SMUL_SMUL_SYM] in
  let split th =
    let r = rand(rator(concl th)) and m = rand(concl th) in
    r,mk_icomb(`FST:X#Y->X`,m),mk_icomb(`SND:X#Y->Y`,m) in
  let inst th rule =
    let r,fm,sm = split th in
    BETA_RULE(MATCH_MP
     (REWRITE_RULE[PAIR; FST; SND] (ISPECL [r; fm; sm] rule)) th) in
  let abel th =
    let r,fm,sm = split th in
    REWRITE_RULE[ABELIAN_GROUP_MUL_AC]
     (MATCH_MP (REWRITE_RULE[PAIR; FST; SND]
                 (ISPECL [r; fm; sm] MODULE_IMP_ABELIAN_GROUP)) th) in
  let is_module th =
    try fst(dest_const(fst(strip_comb(concl th)))) = "module"
    with Failure _ -> false in
  fun ths ->
    ASSUM_LIST(fun asl ->
      let masl = filter is_module asl in
      let mths = flat(map (fun th -> mapfilter (inst th) rules) masl)
      and aths = mapfilter abel masl in
      ASM (CONV_TAC o
           GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (module_deep_ss []) 12)
       (ths @ mths @ aths @
        [GROUP_MUL; GROUP_INV; GROUP_ID; RING_MUL; RING_ADD; RING_1;
         GROUP_MUL_LID; GROUP_MUL_RID; GROUP_MUL_LINV; GROUP_MUL_RINV]));;

let MODULE_PLAIN_DEEP_ASM_SIMP_TAC ths =
  ASM (CONV_TAC o
       GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (module_deep_ss []) 12) ths;;

(* ------------------------------------------------------------------------- *)
(* Deep simplification with the laws of the modules in the assumptions.      *)
(* MODULE_DEEP_ASM_SIMP_TAC is MODULE_ASM_SIMP_TAC with                      *)
(* MODULE_PLAIN_DEEP_ASM_SIMP_TAC in place of ASM_SIMP_TAC.                  *)
(* GEN_MODULE_DEEP_ASM_SIMP_TAC rules also instantiates the given rules to   *)
(* the assumptions by MATCH_MP (the laws of a derivation, for example, are   *)
(* used in this way); these instances are simplified with FST and SND,       *)
(* for rules stated for a module M rather than a pair (G,e).                 *)
(* ------------------------------------------------------------------------- *)

let GEN_MODULE_DEEP_ASM_SIMP_TAC =
  let mrules =
   [MODULE_SMUL; MODULE_SMUL_MUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL;
    MODULE_1_SMUL; MODULE_0_SMUL; MODULE_SMUL_ID; MODULE_NEG_SMUL;
    MODULE_SMUL_INV; MODULE_SUB_SMUL; MODULE_SMUL_DIV; MODULE_SMUL_POW;
    MODULE_SMUL_ZPOW; MODULE_OF_NUM_SMUL; MODULE_OF_INT_SMUL] in
  let is_module th =
    try let c,args = strip_comb(concl th) in
        fst(dest_const c) = "module" && length args = 2
    with Failure _ -> false in
  let inst th rule =
    let r = rand(rator(concl th)) and m = rand(concl th) in
    let fm = mk_icomb(`FST:X#Y->X`,m) and sm = mk_icomb(`SND:X#Y->Y`,m) in
    BETA_RULE(PURE_REWRITE_RULE[FST; SND]
     (MP (ISPECL [r; fm; sm] rule)
         (GEN_REWRITE_RULE RAND_CONV [GSYM PAIR] th))) in
  fun rules ths ->
    ASSUM_LIST(fun asl ->
      MODULE_PLAIN_DEEP_ASM_SIMP_TAC(ths @ flat(map (fun th ->
        (if is_module th then mapfilter (inst th) mrules else []) @
        mapfilter (REWRITE_RULE[FST; SND] o BETA_RULE o C MATCH_MP th)
                  rules) asl)));;

let MODULE_DEEP_ASM_SIMP_TAC = GEN_MODULE_DEEP_ASM_SIMP_TAC [];;

(* ------------------------------------------------------------------------- *)
(* Cancellation of scalars. A unit of the ring, and a nonzero scalar over a  *)
(* field, act injectively on a module; and over a field a x = b x for a      *)
(* nonzero x only if a = b.                                                  *)
(* ------------------------------------------------------------------------- *)

let MODULE_SMUL_LCANCEL_UNIT = prove
 (`!r (M:B group#(A->B->B)) u x y.
        module r M /\ ring_unit r u /\
        x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
        ==> (SND M u x = SND M u y <=> x = y)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `u:A`; `x:B`; `y:B`] THEN
  STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `u:A`]
    GROUP_ISOMORPHISM_MODULE_SMUL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  REWRITE_TAC[group_monomorphism] THEN ASM_MESON_TAC[]);;

let MODULE_SMUL_UNIT_EQ_ID = prove
 (`!r (M:B group#(A->B->B)) u x.
        module r M /\ ring_unit r u /\ x IN group_carrier(FST M)
        ==> (SND M u x = group_id(FST M) <=> x = group_id(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `u:A`; `x:B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier r /\ ring_inv r u IN ring_carrier r /\
    ring_mul r (ring_inv r u) u = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_INV; RING_MUL_LINV; ring_unit]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL [ALL_TAC; MODULE_ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_MUL_SMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ring_inv r u:A`; `u:A`; `x:B`]) THEN
  ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[]);;

let FIELD_MODULE_SMUL_EQ_ID = prove
 (`!r G (e:A->B->B) a x.
        field r /\ module r (G,e) /\
        a IN ring_carrier r /\ ~(a = ring_0 r) /\ x IN group_carrier G /\
        e a x = group_id G
        ==> x = group_id G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL_ID) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_MUL_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_1_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_mul r (ring_inv r a) a) x` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_LINV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV]);;

let MODULE_SMUL_RCANCEL = prove
 (`!k G (e:A->B->B) a b x.
        field k /\ module k (G,e) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        x IN group_carrier G /\ ~(x = group_id G) /\ e a x = e b x
        ==> a = b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`] RING_SUB_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_CASES_TAC `ring_sub k a b:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `ring_sub k a b:A`;
                 `x:B`] FIELD_MODULE_SMUL_EQ_ID) THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`] MODULE_SUB_SMUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL) THEN
  ASM_SIMP_TAC[GROUP_DIV_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Submodules. As for subgroups and subrings, a submodule is a set: a        *)
(* subgroup of the group of M that is closed under the scalars.              *)
(* Intersections, unions of directed families and sums of submodules are     *)
(* submodules (the sum of s and t is group_setmul G s t), and so are the     *)
(* multiples aM of the module by a scalar a, the multiples of an element by  *)
(* the elements of an ideal, and the preimage of a submodule under a scalar. *)
(* The submodules of r as a module over itself are the ideals, and a subring *)
(* of an algebra that contains the image of the base ring is a submodule.    *)
(* ------------------------------------------------------------------------- *)

let submodule = new_definition
 `submodule (r:A ring) (M:B group#(A->B->B)) s <=>
        s subgroup_of FST M /\
        !a x. a IN ring_carrier r /\ x IN s ==> SND M a x IN s`;;

let SUBMODULE_PAIR = prove
 (`!r G (e:A->B->B) s.
        submodule r (G,e) s <=>
        s subgroup_of G /\
        !a x. a IN ring_carrier r /\ x IN s ==> e a x IN s`,
  REWRITE_TAC[submodule]);;

let SUBMODULE_IMP_SUBGROUP = prove
 (`!r G (e:A->B->B) s. submodule r (G,e) s ==> s subgroup_of G`,
  SIMP_TAC[submodule]);;

let SUBMODULE_IMP_SUBSET = prove
 (`!r G (e:A->B->B) s. submodule r (G,e) s ==> s SUBSET group_carrier G`,
  SIMP_TAC[submodule; SUBGROUP_OF_IMP_SUBSET]);;

let SUBMODULE_IMP_NORMAL_SUBGROUP = prove
 (`!r G (e:A->B->B) n.
        module r (G,e) /\ submodule r (G,e) n ==> n normal_subgroup_of G`,
  MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
            SUBMODULE_IMP_SUBGROUP]);;

let SUBMODULE_CLOSED = prove
 (`!r G (e:A->B->B) s.
        submodule r (G,e) s
        ==> group_id G IN s /\
            (!x. x IN s ==> x IN group_carrier G) /\
            (!x. x IN s ==> group_inv G x IN s) /\
            (!x y. x IN s /\ y IN s ==> group_mul G x y IN s) /\
            (!a x. a IN ring_carrier r /\ x IN s ==> e a x IN s)`,
  REWRITE_TAC[submodule; subgroup_of; SUBSET] THEN MESON_TAC[]);;

let IN_SUBMODULE_SMUL = prove
 (`!r (M:B group#(A->B->B)) s.
        submodule r M s
        ==> !a x. a IN ring_carrier r /\ x IN s ==> SND M a x IN s`,
  REWRITE_TAC[FORALL_PAIR_THM; submodule; SND] THEN MESON_TAC[]);;

let SUBMODULE_EQ = prove
 (`!r G (e:A->B->B) e' s.
        (!a x. a IN ring_carrier r /\ x IN group_carrier G ==> e a x = e' a x)
        ==> (submodule r (G,e) s <=> submodule r (G,e') s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[submodule] THEN
  ASM_CASES_TAC `(s:B->bool) subgroup_of G` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_MESON_TAC[]);;

let MODULE_SUBMODULE = prove
 (`!r G (e:A->B->B) s.
        module r (G,e) /\ submodule r (G,e) s
        ==> module r (subgroup_generated G s,e)`,
  REWRITE_TAC[module_def; submodule] THEN
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
              MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED]);;

let SUBMODULE_CARRIER = prove
 (`!r G (e:A->B->B). module r (G,e) ==> submodule r (G,e) (group_carrier G)`,
  SIMP_TAC[submodule; CARRIER_SUBGROUP_OF; module_def]);;

let SUBMODULE_CARRIER_GEN = prove
 (`!r (M:B group#(A->B->B)).
        module r M ==> submodule r M (group_carrier(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SUBMODULE_CARRIER]);;

let SUBMODULE_TRIVIAL = prove
 (`!r G (e:A->B->B). module r (G,e) ==> submodule r (G,e) {group_id G}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[submodule; TRIVIAL_SUBGROUP_OF; IN_SING] THEN
  FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP MODULE_SMUL_ID th]));;

let SUBMODULE_INTER = prove
 (`!r (M:B group#(A->B->B)) s t.
        submodule r M s /\ submodule r M t
        ==> submodule r M (s INTER t)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  SIMP_TAC[submodule; SUBGROUP_OF_INTER; IN_INTER]);;

let SUBMODULE_INTERS = prove
 (`!r (M:B group#(A->B->B)) u.
        (!s. s IN u ==> submodule r M s) /\ ~(u = {})
        ==> submodule r M (INTERS u)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[submodule; IN_INTERS] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTERS THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let SUBMODULE_UNIONS_DIRECTED = prove
 (`!r (M:B group#(A->B->B)) u.
        ~(u = {}) /\ (!s. s IN u ==> submodule r M s) /\
        (!s t. s IN u /\ t IN u ==> ?w. w IN u /\ s UNION t SUBSET w)
        ==> submodule r M (UNIONS u)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[submodule; subgroup_of; IN_UNIONS; SUBSET; IN_UNION;
              GSYM MEMBER_NOT_EMPTY] THEN
  MESON_TAC[]);;

let SUBMODULE_GROUP_SETMUL = prove
 (`!r G (e:A->B->B) s t.
        module r (G,e) /\ submodule r (G,e) s /\ submodule r (G,e) t
        ==> submodule r (G,e) (group_setmul G s t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  REWRITE_TAC[submodule] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_SETMUL THEN ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET group_carrier G /\ t SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `z:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`(e:A->B->B) a x`; `(e:A->B->B) a y`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[submodule]) THEN
  SUBGOAL_THEN `(x:B) IN group_carrier G /\ (y:B) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MODULE_ASM_SIMP_TAC[]);;

let SUBMODULE_IMAGE_SMUL = prove
 (`!r G (e:A->B->B) a.
        module r (G,e) /\ a IN ring_carrier r
        ==> submodule r (G,e) (IMAGE (e a) (group_carrier G))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[submodule] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `a:A`]
      GROUP_HOMOMORPHISM_MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_GROUP_IMAGE) THEN
    REWRITE_TAC[group_image];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(e:A->B->B) c x` THEN
    MODULE_ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_mul r c a) x` THEN
    CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `c:A`; `a:A`] RING_MUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MODULE_ASM_SIMP_TAC[]]);;

let SUBMODULE_SETMUL_IMAGE_SMUL = prove
 (`!r G (e:A->B->B) n a.
        module r (G,e) /\ submodule r (G,e) n /\ a IN ring_carrier r
        ==> submodule r (G,e)
             (group_setmul G n (IMAGE (e a) (group_carrier G)))`,
  SIMP_TAC[SUBMODULE_GROUP_SETMUL; SUBMODULE_IMAGE_SMUL]);;

let SUBMODULE_SMUL_PREIMAGE = prove
 (`!r G (e:A->B->B) a t.
        module r (G,e) /\ a IN ring_carrier r /\ submodule r (G,e) t
        ==> submodule r (G,e) {x | x IN group_carrier G /\ e a x IN t}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[submodule] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `G:B group` THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`b:A`; `x:B`] THEN STRIP_TAC THEN
    CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->B->B) a (e b x) = e b (e a x)` SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [SUBMODULE_PAIR]) THEN
      ASM_REWRITE_TAC[]]]);;

let SUBMODULE_IDEAL_SMUL = prove
 (`!r G (e:A->B->B) j x.
        module r (G,e) /\ ring_ideal r j /\ x IN group_carrier G
        ==> submodule r (G,e) {e a x | a IN j}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  REWRITE_TAC[submodule; SIMPLE_IMAGE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ring_additive_group r:A group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT;
                 RING_IDEAL_IMP_SUBGROUP];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_mul r c a:A` THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_LMUL] THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL th)) THEN
    ASM SET_TAC[]]);;

let SUBMODULE_OF_SUBGROUP_GENERATED = prove
 (`!r G (e:A->B->B) s u.
        submodule r (G,e) s
        ==> (submodule r (subgroup_generated G s,e) u <=>
             submodule r (G,e) u /\ u SUBSET s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[submodule; SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN MESON_TAC[]);;

let SUBMODULE_RING_MODULE = prove
 (`!r j:A->bool. submodule r (ring_module r) j <=> ring_ideal r j`,
  REWRITE_TAC[ring_module; submodule; ring_ideal; subgroup_of;
              RING_ADDITIVE_GROUP] THEN
  MESON_TAC[]);;

let SUBRING_SUBMODULE_ALGEBRA_MODULE = prove
 (`!r s (h:A->B) K.
        K subring_of s /\ (!a. a IN ring_carrier r ==> h a IN K)
        ==> submodule r (algebra_module (r,s) h) K`,
  REWRITE_TAC[algebra_module; submodule; subgroup_of; RING_ADDITIVE_GROUP;
              subring_of] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The module on a submodule. module_on M s has the group that s generates   *)
(* in the group of M and the scalars of M. It is defined for any pair M and  *)
(* any set s, and needs no ring. For a subgroup s its carrier is s, and for  *)
(* a submodule s of a module M it is a module: the submodule s as a module   *)
(* in its own right. At a pair (G,e) it is (subgroup_generated G s,e), and   *)
(* the statements about pairs have it in that form.                          *)
(* ------------------------------------------------------------------------- *)

let module_on = new_definition
 `module_on (M:B group#(A->B->B)) s = subgroup_generated (FST M) s,SND M`;;

let MODULE_ON_PAIR = prove
 (`!G (e:A->B->B) s. module_on (G,e) s = subgroup_generated G s,e`,
  REWRITE_TAC[module_on]);;

let MODULE_ON = prove
 (`!(M:B group#(A->B->B)) s.
        FST(module_on M s) = subgroup_generated (FST M) s /\
        SND(module_on M s) = SND M`,
  REWRITE_TAC[module_on]);;

let CARRIER_MODULE_ON = prove
 (`!(M:B group#(A->B->B)) s.
        s subgroup_of FST M ==> group_carrier(FST(module_on M s)) = s`,
  SIMP_TAC[module_on; CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

let CARRIER_MODULE_ON_SUBMODULE = prove
 (`!r (M:B group#(A->B->B)) s.
        submodule r M s ==> group_carrier(FST(module_on M s)) = s`,
  SIMP_TAC[submodule; CARRIER_MODULE_ON]);;

let MODULE_MODULE_ON = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M /\ submodule r M s ==> module r (module_on M s)`,
  REWRITE_TAC[FORALL_PAIR_THM; module_on; MODULE_SUBMODULE]);;

let MODULE_ON_CARRIER = prove
 (`!M:B group#(A->B->B). module_on M (group_carrier(FST M)) = M`,
  REWRITE_TAC[module_on; SUBGROUP_GENERATED_GROUP_CARRIER]);;

let MODULE_ON_IDEMPOT = prove
 (`!(M:B group#(A->B->B)) s t.
        s SUBSET t ==> module_on (module_on M t) s = module_on M s`,
  SIMP_TAC[module_on; SUBGROUP_GENERATED_IDEMPOT]);;

(* ------------------------------------------------------------------------- *)
(* The span of a set, and the submodule that it generates. module_span r M s *)
(* is the intersection of the submodules of M that contain the elements of s *)
(* in the carrier (s itself need not lie in the carrier). It is cut with the *)
(* carrier in its definition, so that it is a subset of the carrier whether  *)
(* or not M is a module. submodule_generated r M s is the module on the span *)
(* of s: the span as a module in its own right. The span of a union is the   *)
(* sum of the spans, an element of a span lies in the span of a finite       *)
(* subset, and the spans in r as a module over itself are the generated      *)
(* ideals.                                                                   *)
(* ------------------------------------------------------------------------- *)

let module_span = new_definition
 `module_span (r:A ring) (M:B group#(A->B->B)) s =
        group_carrier(FST M) INTER
        INTERS {t | submodule r M t /\
                    (group_carrier(FST M) INTER s) SUBSET t}`;;

let MODULE_SPAN_PAIR = prove
 (`!r G (e:A->B->B) s.
        module_span r (G,e) s =
        group_carrier G INTER
        INTERS {t | submodule r (G,e) t /\
                    (group_carrier G INTER s) SUBSET t}`,
  REWRITE_TAC[module_span]);;

let SUBMODULE_MODULE_SPAN = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M ==> submodule r M (module_span r M s)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_span] THEN
  MATCH_MP_TAC SUBMODULE_INTER THEN ASM_SIMP_TAC[SUBMODULE_CARRIER] THEN
  MATCH_MP_TAC SUBMODULE_INTERS THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM MEMBER_NOT_EMPTY] THEN
  CONJ_TAC THENL [SIMP_TAC[]; EXISTS_TAC `group_carrier G:B->bool`] THEN
  ASM_SIMP_TAC[SUBMODULE_CARRIER; INTER_SUBSET]);;

let SUBGROUP_MODULE_SPAN = prove
 (`!r (M:B group#(A->B->B)) s. module_span r M s subgroup_of FST M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_span] THEN
  ASM_CASES_TAC
   `{t | submodule r (M:B group#(A->B->B)) t /\
         group_carrier(FST M) INTER s SUBSET t} = {}`
  THENL
   [ASM_REWRITE_TAC[INTERS_0; INTER_UNIV; CARRIER_SUBGROUP_OF];
    MATCH_MP_TAC SUBGROUP_OF_INTER THEN REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    MATCH_MP_TAC SUBGROUP_OF_INTERS THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; submodule] THEN SIMP_TAC[]]);;

let MODULE_SPAN_SUBSET = prove
 (`!r G (e:A->B->B) s. module_span r (G,e) s SUBSET group_carrier G`,
  REWRITE_TAC[module_span; INTER_SUBSET]);;

let MODULE_SPAN_SUBSET_GEN = prove
 (`!r (M:B group#(A->B->B)) s.
        module_span r M s SUBSET group_carrier(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; MODULE_SPAN_SUBSET]);;

let MODULE_SPAN_SUPERSET_GEN = prove
 (`!r G (e:A->B->B) s.
        group_carrier G INTER s SUBSET module_span r (G,e) s`,
  REWRITE_TAC[module_span; SUBSET_INTER; INTER_SUBSET; SUBSET_INTERS;
              IN_ELIM_THM] THEN
  SIMP_TAC[]);;

let MODULE_SPAN_SUPERSET = prove
 (`!r G (e:A->B->B) s.
        s SUBSET group_carrier G ==> s SUBSET module_span r (G,e) s`,
  MESON_TAC[MODULE_SPAN_SUPERSET_GEN;
            SET_RULE `(s:B->bool) SUBSET t ==> t INTER s = s`]);;

let MODULE_SPAN_SUPERSET_EQ = prove
 (`!r G (e:A->B->B) s.
        s SUBSET module_span r (G,e) s <=> s SUBSET group_carrier G`,
  MESON_TAC[MODULE_SPAN_SUPERSET; MODULE_SPAN_SUBSET; SUBSET_TRANS]);;

let MODULE_SPAN_INC = prove
 (`!r G (e:A->B->B) s x.
        s SUBSET group_carrier G /\ x IN s ==> x IN module_span r (G,e) s`,
  MESON_TAC[MODULE_SPAN_SUPERSET; SUBSET]);;

let MODULE_SPAN_INC_GEN = prove
 (`!(r:A ring) (M:B group#(A->B->B)) s x.
        x IN group_carrier(FST M) /\ x IN s ==> x IN module_span r M s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p1:B group`; `p2:A->B->B`; `s:B->bool`]
    MODULE_SPAN_SUPERSET_GEN) THEN
  REWRITE_TAC[SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let MODULE_SPAN_MINIMAL = prove
 (`!r G (e:A->B->B) s t.
        submodule r (G,e) t /\ group_carrier G INTER s SUBSET t
        ==> module_span r (G,e) s SUBSET t`,
  REWRITE_TAC[module_span; SUBSET; IN_INTER; IN_INTERS; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let MODULE_SPAN_MINIMAL_GEN = prove
 (`!r (M:B group#(A->B->B)) s t.
        submodule r M t /\ group_carrier(FST M) INTER s SUBSET t
        ==> module_span r M s SUBSET t`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; MODULE_SPAN_MINIMAL]);;

let MODULE_SPAN_MINIMAL_EQ = prove
 (`!r G (e:A->B->B) s t.
        submodule r (G,e) t
        ==> (module_span r (G,e) s SUBSET t <=>
             group_carrier G INTER s SUBSET t)`,
  MESON_TAC[MODULE_SPAN_MINIMAL; MODULE_SPAN_SUPERSET_GEN; SUBSET_TRANS]);;

let MODULE_SPAN_MONO = prove
 (`!r (M:B group#(A->B->B)) s t.
        s SUBSET t ==> module_span r M s SUBSET module_span r M t`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[module_span; SUBSET; IN_INTERS; IN_ELIM_THM; IN_INTER] THEN
  MESON_TAC[]);;

let MODULE_SPAN_EQ_SELF = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M
        ==> (module_span r M s = s <=> submodule r M s)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_MODULE_SPAN];
    DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[INTER_SUBSET];
      MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
      ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]]]);;

let MODULE_SPAN_OF_SUBMODULE = prove
 (`!r (M:B group#(A->B->B)) s. submodule r M s ==> module_span r M s = s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[INTER_SUBSET];
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
    ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]]);;

let MODULE_SPAN_SPAN = prove
 (`!r (M:B group#(A->B->B)) s.
        module_span r M (module_span r M s) = module_span r M s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [module_span] THEN
    REWRITE_TAC[SUBSET_INTER; MODULE_SPAN_SUBSET; SUBSET_INTERS;
                IN_ELIM_THM] THEN
    X_GEN_TAC `t:B->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> c INTER s SUBSET (t:B->bool)`) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN REWRITE_TAC[MODULE_SPAN_SUBSET]]);;

let MODULE_SPAN_RESTRICT = prove
 (`!r G (e:A->B->B) s.
        module_span r (G,e) s = module_span r (G,e) (group_carrier G INTER s)`,
  REWRITE_TAC[module_span;
              SET_RULE `g INTER (g INTER s):B->bool = g INTER s`]);;

let MODULE_SPAN_EQ = prove
 (`!r (M:B group#(A->B->B)) N s.
        FST M = FST N /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
               ==> SND M a x = SND N a x)
        ==> module_span r M s = module_span r N s`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `G':B group`; `e':A->B->B`;
    `s:B->bool`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[module_span] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; submodule] THEN
  X_GEN_TAC `t:B->bool` THEN
  ASM_CASES_TAC `(t:B->bool) subgroup_of G'` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier r /\ x IN t ==> (e:A->B->B) a x = e' a x`
  (fun th -> SIMP_TAC[th]) THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[subgroup_of; SUBSET]);;

let MODULE_SPAN_CLOSED = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> (!s. group_id G IN module_span r (G,e) s) /\
            (!s x. x IN module_span r (G,e) s ==> x IN group_carrier G) /\
            (!s x. x IN module_span r (G,e) s
                   ==> group_inv G x IN module_span r (G,e) s) /\
            (!s x y. x IN module_span r (G,e) s /\ y IN module_span r (G,e) s
                     ==> group_mul G x y IN module_span r (G,e) s) /\
            (!s a x. a IN ring_carrier r /\ x IN module_span r (G,e) s
                     ==> e a x IN module_span r (G,e) s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(GEN `s:B->bool` (ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                                  `s:B->bool`] SUBMODULE_MODULE_SPAN)) THEN
  ASM_REWRITE_TAC[submodule; subgroup_of; SUBSET] THEN MESON_TAC[]);;

let submodule_generated = new_definition
 `submodule_generated (r:A ring) (M:B group#(A->B->B)) s =
        module_on M (module_span r M s)`;;

let SUBMODULE_GENERATED_PAIR = prove
 (`!r G (e:A->B->B) s.
        submodule_generated r (G,e) s =
        subgroup_generated G (module_span r (G,e) s),e`,
  REWRITE_TAC[submodule_generated; module_on]);;

let MODULE_SUBMODULE_GENERATED = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M ==> module r (submodule_generated r M s)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  SIMP_TAC[SUBMODULE_GENERATED_PAIR; MODULE_SUBMODULE;
           SUBMODULE_MODULE_SPAN]);;

let SUBMODULE_GENERATED = prove
 (`(!r (M:B group#(A->B->B)) s.
        group_carrier(FST(submodule_generated r M s)) = module_span r M s) /\
   (!r (M:B group#(A->B->B)) s.
        group_id(FST(submodule_generated r M s)) = group_id(FST M)) /\
   (!r (M:B group#(A->B->B)) s.
        group_inv(FST(submodule_generated r M s)) = group_inv(FST M)) /\
   (!r (M:B group#(A->B->B)) s.
        group_mul(FST(submodule_generated r M s)) = group_mul(FST M)) /\
   (!r (M:B group#(A->B->B)) s.
        SND(submodule_generated r M s) = SND M)`,
  REWRITE_TAC[submodule_generated; module_on;
              CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
  REWRITE_TAC[module_span; GSYM INTERS_INSERT] THEN
  MATCH_MP_TAC SUBGROUP_OF_INTERS THEN
  REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; CARRIER_SUBGROUP_OF] THEN
  SIMP_TAC[IN_ELIM_THM; submodule]);;

let SUBMODULE_GENERATED_CARRIER = prove
 (`!r (M:B group#(A->B->B)).
        submodule_generated r M (group_carrier(FST M)) = M`,
  REWRITE_TAC[FORALL_PAIR_THM; SUBMODULE_GENERATED_PAIR; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  SUBGOAL_THEN `module_span (r:A ring) (G,e:A->B->B) (group_carrier G) =
                group_carrier (G:B group)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[MODULE_SPAN_SUBSET] THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN REWRITE_TAC[SUBSET_REFL];
    REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER]]);;

let SUBMODULE_GENERATED_EQ_MODULE_ON = prove
 (`!r (M:B group#(A->B->B)) s.
        submodule r M s ==> submodule_generated r M s = module_on M s`,
  SIMP_TAC[submodule_generated; MODULE_SPAN_OF_SUBMODULE]);;

let ALGEBRA_MODULE_SUBRING_GENERATED = prove
 (`!r s (h:A->B) K.
        K subring_of s /\ (!a. a IN ring_carrier r ==> h a IN K)
        ==> algebra_module (r,subring_generated s K) h =
            submodule_generated r (algebra_module (r,s) h) K`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `K:B->bool`]
    SUBRING_SUBMODULE_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `module_span r (algebra_module (r,s) (h:A->B)) K = K`
    MP_TAC THENL
   [ASM_SIMP_TAC[MODULE_SPAN_OF_SUBMODULE]; ALL_TAC] THEN
  REWRITE_TAC[algebra_module; SUBMODULE_GENERATED_PAIR] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBRING_IMP_SUBGROUP_ADDITIVE] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBRING_GENERATED; RING_ADDITIVE_GROUP];
    REWRITE_TAC[SUBRING_GENERATED]]);;

let MODULE_SPAN_0 = prove
 (`!r G (e:A->B->B) s. group_id G IN module_span r (G,e) s`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `s:B->bool`]
    (CONJUNCT1 SUBMODULE_GENERATED)) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MESON_TAC[SUBMODULE_GENERATED; GROUP_ID; FST]);;

let MODULE_SPAN_EMPTY = prove
 (`!r G (e:A->B->B).
        module r (G,e) ==> module_span r (G,e) {} = {group_id G}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_TRIVIAL; INTER_EMPTY; EMPTY_SUBSET];
    REWRITE_TAC[SING_SUBSET] THEN
    FIRST_ASSUM(MP_TAC o SPEC `{}:B->bool` o
                MATCH_MP SUBMODULE_MODULE_SPAN) THEN
    SIMP_TAC[submodule; subgroup_of]]);;

let MODULE_SPAN_SING = prove
 (`!r G (e:A->B->B) x.
        module r (G,e) /\ x IN group_carrier G
        ==> module_span r (G,e) {x} = {e a x | a IN ring_carrier r}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN REWRITE_TAC[submodule] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_additive_group r:A group`; `G:B group`;
                     `\a. (e:A->B->B) a x`] SUBGROUP_GROUP_IMAGE) THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT; group_image;
                   RING_ADDITIVE_GROUP; SIMPLE_IMAGE];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `ring_mul r a b:A` THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th; RING_MUL]);
      ASM_SIMP_TAC[SET_RULE `(x:B) IN s ==> s INTER {x} = {x}`; SING_SUBSET;
                   IN_ELIM_THM] THEN
      EXISTS_TAC `ring_1 r:A` THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL th; RING_1])];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `{x:B}`]
                  SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[submodule] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[GSYM SING_SUBSET] THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM_REWRITE_TAC[SING_SUBSET]]);;

let MODULE_SPAN_UNION = prove
 (`!r G (e:A->B->B) s t.
        module r (G,e)
        ==> module_span r (G,e) (s UNION t) =
            group_setmul G (module_span r (G,e) s) (module_span r (G,e) t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_GROUP_SETMUL; SUBMODULE_MODULE_SPAN] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_UNION; group_setmul; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`x:B`; `group_id G:B`];
      MAP_EVERY EXISTS_TAC [`group_id G:B`; `x:B`]] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID] THEN
    ASM_SIMP_TAC[REWRITE_RULE[SUBSET; IN_INTER] MODULE_SPAN_SUPERSET_GEN;
                 MODULE_SPAN_0];
    REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN
    X_GEN_TAC `z:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `module_span r (G,e) s SUBSET module_span r (G,(e:A->B->B)) (s UNION t) /\
      module_span r (G,e) t SUBSET module_span r (G,e) (s UNION t)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `s UNION t:B->bool`]
                  SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[submodule; subgroup_of] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]]);;

let MODULE_SPAN_UNION_RIGHT = prove
 (`!r (M:B group#(A->B->B)) s t.
        module_span r M (s UNION module_span r M t) =
        module_span r M (s UNION t)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`; `t:B->bool`] THEN
  GEN_REWRITE_TAC LAND_CONV [module_span] THEN
  GEN_REWRITE_TAC RAND_CONV [module_span] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `u:B->bool` THEN
  ASM_CASES_TAC `submodule r (G,e:A->B->B) u` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:B->bool`;
                 `u:B->bool`] MODULE_SPAN_MINIMAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:B->bool`]
    MODULE_SPAN_SUPERSET_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:B->bool`]
    MODULE_SPAN_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN SET_TAC[]);;

let MODULE_SPAN_INSERT = prove
 (`!r G (e:A->B->B) s x.
        module r (G,e) /\ x IN group_carrier G
        ==> module_span r (G,e) (x INSERT s) =
            {group_mul G (e a x) y | a,y |
             a IN ring_carrier r /\ y IN module_span r (G,e) s}`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[SET_RULE `(x:B) INSERT s = {x} UNION s`] THEN
  ASM_SIMP_TAC[MODULE_SPAN_UNION; MODULE_SPAN_SING] THEN
  REWRITE_TAC[group_setmul] THEN SET_TAC[]);;

let MODULE_SPAN_UNION_INSERT = prove
 (`!r G (e:A->B->B) t f a.
        module_span r (G,e) (t UNION (a INSERT f)) =
        module_span r (G,e) (a INSERT module_span r (G,e) (t UNION f))`,
  REPEAT GEN_TAC THEN
  SUBST1_TAC(SET_RULE
   `(t:B->bool) UNION (a INSERT f) = {a} UNION (t UNION f)`) THEN
  SUBST1_TAC(SET_RULE
   `(a:B) INSERT module_span r (G,e:A->B->B) (t UNION f) =
    {a} UNION module_span r (G,e) (t UNION f)`) THEN
  REWRITE_TAC[MODULE_SPAN_UNION_RIGHT]);;

let MODULE_SPAN_INSERT_SUBMODULE = prove
 (`!r G (e:A->B->B) N x.
        module r (G,e) /\ submodule r (G,e) N /\ x IN group_carrier G
        ==> !z. z IN module_span r (G,e) (x INSERT N) <=>
                ?a w. a IN ring_carrier r /\ w IN N /\
                      z = group_mul G (e a x) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`;
                 `x:B`] MODULE_SPAN_INSERT) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `N:B->bool`]
    MODULE_SPAN_EQ_SELF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

let MODULE_SPAN_FINITARY = prove
 (`!r (M:B group#(A->B->B)) s x.
        module r M /\ x IN module_span r M s
        ==> ?t. FINITE t /\ t SUBSET s /\ x IN module_span r M t`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_SPAN_CLOSED) THEN
  SUBGOAL_THEN
   `module_span r (G,e) s SUBSET
    {x | ?t. FINITE t /\ t SUBSET s /\ x IN module_span r (G,(e:A->B->B)) t}`
  MP_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[submodule; subgroup_of; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      EXISTS_TAC `{}:B->bool` THEN ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET];
      ASM_MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`u:B`; `v:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `t1:B->bool` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `t2:B->bool` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `t1 UNION t2:B->bool` THEN
      ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
      SUBGOAL_THEN
       `module_span r (G,e) t1 SUBSET
        module_span r (G,(e:A->B->B)) (t1 UNION t2) /\
        module_span r (G,e) t2 SUBSET module_span r (G,e) (t1 UNION t2)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[];
        ASM_MESON_TAC[SUBSET]];
      ASM_MESON_TAC[]];
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
    STRIP_TAC THEN EXISTS_TAC `{y:B}` THEN
    ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET] THEN
    ASM_SIMP_TAC[REWRITE_RULE[SUBSET; IN_INTER] MODULE_SPAN_SUPERSET_GEN;
                 IN_SING]]);;

let FINITE_MODULE_SPAN = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M /\ FINITE(ring_carrier r) /\ FINITE s /\
        s SUBSET group_carrier(FST M)
        ==> FINITE(module_span r M s)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{group_id G:B}` THEN REWRITE_TAC[FINITE_SING] THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_TRIVIAL; INTER_EMPTY; EMPTY_SUBSET];
    MAP_EVERY X_GEN_TAC [`x:B`; `s:B->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MODULE_SPAN_INSERT] THEN
    MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_SIMP_TAC[]]);;

(* An element whose coefficient in a linear relation between the elements of *)
(* s is a unit can be left out of s without changing the span.               *)
let MODULE_SPAN_DELETE_UNIT_RELATION = prove
 (`!r G (e:A->B->B) s c a.
        module r (G,e) /\ FINITE s /\ s SUBSET group_carrier G /\
        (!x. x IN s ==> c x IN ring_carrier r) /\
        group_sum G s (\x. e (c x) x) = group_id G /\
        ring_unit r (c a)
        ==> module_span r (G,e) (s DELETE a) = module_span r (G,e) s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  SIMP_TAC[MODULE_SPAN_MONO; DELETE_SUBSET] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
  ABBREV_TAC `n = module_span (r:A ring) (G,e:A->B->B) (s DELETE (a:B))` THEN
  SUBGOAL_THEN `submodule (r:A ring) (G,e:A->B->B) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN s /\ ~(x = a) ==> x IN n` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "n" THEN
    MATCH_MP_TAC MODULE_SPAN_INC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:B = a` THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "smul"))))) THEN
  SUBGOAL_THEN `(e:A->B->B) (c a) a IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_sum G (s DELETE a) (\x. (e:A->B->B) (c x) x) IN n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[] (ISPEC `\z:B. z IN n` GROUP_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[IN_DELETE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `a:B`; `s DELETE (a:B)`;
                 `\x. (e:A->B->B) (c x) x`] ABELIAN_GROUP_SUM_CLAUSES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  ASM_SIMP_TAC[INSERT_DELETE; IN_DELETE; FINITE_RESTRICT; FINITE_DELETE] THEN
  DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[GSYM GROUP_RINV_EQ] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `a = (e:A->B->B) (ring_inv r (c a)) (e (c a) a)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th);
                   MATCH_MP MODULE_1_SMUL th; RING_INV; RING_MUL_LINV]);
    ALL_TAC] THEN
  USE_THEN "smul" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_INV] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
                     rator(lhs(concl th)) = `group_inv (G:B group)`)) THEN
  ASM_SIMP_TAC[]);;

let MODULE_SPAN_SCALAR_CLOSED_SUBGROUP = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (t0:B->bool).
        module r (G,e) /\ t0 SUBSET group_carrier G /\
        (!c x. c IN ring_carrier r /\ x IN t0 ==> e c x IN t0)
        ==> module_span r (G,e) t0 =
            group_carrier(subgroup_generated G t0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    REWRITE_TAC[SUBGROUP_GENERATED_SUBSET_CARRIER] THEN
    REWRITE_TAC[submodule; SUBGROUP_SUBGROUP_GENERATED] THEN
    MAP_EVERY X_GEN_TAC [`c:A`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_homomorphism (G,G) ((e:A->B->B) c)` ASSUME_TAC THENL
     [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[MODULE_SMUL; MODULE_SMUL_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:B group`; `G:B group`; `(e:A->B->B) c`; `t0:B->bool`]
      SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
    DISCH_THEN(MP_TAC o AP_TERM `\s:B->bool. (e:A->B->B) c x IN s`) THEN
    BETA_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (y:B) IN s ==> y IN t`) THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_MONO THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[MODULE_SPAN_SUPERSET] THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    EXISTS_TAC `r:A ring` THEN EXISTS_TAC `e:A->B->B` THEN
    MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[]]);;

let MODULE_SPAN_SUBGROUP_GENERATED = prove
 (`!r G (e:A->B->B) s t.
        submodule r (G,e) s /\ t SUBSET s
        ==> module_span r (subgroup_generated G s,e) t =
            module_span r (G,e) t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_OF_SUBGROUP_GENERATED) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [MODULE_SPAN_PAIR] THEN
    REWRITE_TAC[SUBSET_INTER; SUBSET_INTERS; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (s:B->bool)`;
                     `e:A->B->B`; `t:B->bool`] MODULE_SPAN_SUBSET) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN ASM SET_TAC[];
      X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN
      TRANS_TAC SUBSET_TRANS `s INTER u:B->bool` THEN
      REWRITE_TAC[INTER_SUBSET] THEN
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; INTER_SUBSET;
                   SUBMODULE_INTER] THEN
      ASM SET_TAC[]];
    SUBGOAL_THEN
     `submodule r (subgroup_generated G s,e:A->B->B)
                  (module_span r (subgroup_generated G s,e) t)`
    MP_TAC THENL
     [REWRITE_TAC[MODULE_SPAN_PAIR; GSYM INTERS_INSERT] THEN
      MATCH_MP_TAC SUBMODULE_INTERS THEN
      REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET_REFL];
      ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (s:B->bool)`;
                   `e:A->B->B`; `t:B->bool`] MODULE_SPAN_SUPERSET_GEN) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN ASM SET_TAC[]]);;

let MODULE_SPAN_RING_MODULE = prove
 (`!r s:A->bool. module_span r (ring_module r) s = ideal_generated r s`,
  REWRITE_TAC[ring_module; module_span; GSYM ideal_generated;
              REWRITE_RULE[ring_module] SUBMODULE_RING_MODULE;
              RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[SET_RULE `s INTER t:A->bool = t <=> t SUBSET s`;
              IDEAL_GENERATED_SUBSET]);;

let MODULE_SPAN_IDEAL_MODULE = prove
 (`!r m s:A->bool.
        ring_ideal r m /\ s SUBSET m
        ==> module_span r (module_on (ring_module r) m) s =
            ideal_generated r s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_on; ring_module; FST; SND] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                 `ring_mul r:A->A->A`; `m:A->bool`; `s:A->bool`]
        MODULE_SPAN_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                  SUBMODULE_RING_MODULE; MODULE_SPAN_RING_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* Quotient modules. The group of quotient_module M n is the quotient group  *)
(* by n, whose elements are the right cosets of n. The scalars have a        *)
(* choice-free definition: a takes a coset c to the sum of n and the image   *)
(* of c under a, which for the coset of x is the coset of a x. The           *)
(* submodules of a quotient M/n correspond to the submodules of M that       *)
(* contain n.                                                                *)
(* ------------------------------------------------------------------------- *)

let quotient_module = new_definition
 `quotient_module (M:B group#(A->B->B)) n =
        quotient_group (FST M) n,
        (\a c. group_setmul (FST M) n (IMAGE (SND M a) c))`;;

let QUOTIENT_MODULE_PAIR = prove
 (`!G (e:A->B->B) n.
        quotient_module (G,e) n =
        quotient_group G n,(\a c. group_setmul G n (IMAGE (e a) c))`,
  REWRITE_TAC[quotient_module]);;

let QUOTIENT_MODULE_SMUL = prove
 (`!r G (e:A->B->B) n.
        module r (G,e) /\ submodule r (G,e) n
        ==> !a x. a IN ring_carrier r /\ x IN group_carrier G
                  ==> group_setmul G n (IMAGE (e a) (right_coset G n x)) =
                      right_coset G n (e a x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SUBMODULE_PAIR]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_NONEMPTY) THEN
  SUBGOAL_THEN
   `IMAGE ((e:A->B->B) a) (right_coset G n x) =
    right_coset G (IMAGE (e a) n) (e a x)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `!y. y IN n
          ==> (e:A->B->B) a (group_mul G y x) = group_mul G (e a y) (e a x)`
    MP_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_MUL th]);
      REWRITE_TAC[right_coset; group_setmul] THEN SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[right_coset] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SETMUL_ASSOC o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_SING] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]);
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `IMAGE ((e:A->B->B) a) n`]
                GROUP_SETMUL_RSUBSET_EQ) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMAGE_EQ_EMPTY] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]));;

let MODULE_QUOTIENT_MODULE = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ submodule r M n
        ==> module r (quotient_module M n)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[quotient_module; module_def] THEN
  ASM_SIMP_TAC[ABELIAN_QUOTIENT_GROUP; QUOTIENT_GROUP; SIMPLE_IMAGE] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; ETA_AX] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; MATCH_MP MODULE_SMUL_MUL th;
                 MATCH_MP MODULE_ADD_SMUL th; MATCH_MP MODULE_MUL_SMUL th;
                 MATCH_MP MODULE_1_SMUL th; GROUP_SETMUL_RIGHT_COSET;
                 GROUP_MUL; FUN_IN_IMAGE; RING_ADD; RING_MUL; RING_1]));;

let QUOTIENT_MODULE = prove
 (`(!(M:B group#(A->B->B)) n.
        n normal_subgroup_of FST M
        ==> group_carrier(FST(quotient_module M n)) =
            {right_coset (FST M) n x | x | x IN group_carrier(FST M)}) /\
   (!(M:B group#(A->B->B)) n.
        n normal_subgroup_of FST M
        ==> group_id(FST(quotient_module M n)) = n) /\
   (!(M:B group#(A->B->B)) n.
        n normal_subgroup_of FST M
        ==> group_inv(FST(quotient_module M n)) = group_setinv (FST M)) /\
   (!(M:B group#(A->B->B)) n.
        n normal_subgroup_of FST M
        ==> group_mul(FST(quotient_module M n)) = group_setmul (FST M)) /\
   (!(M:B group#(A->B->B)) n.
        SND(quotient_module M n) =
        \a c. group_setmul (FST M) n (IMAGE (SND M a) c))`,
  SIMP_TAC[quotient_module; QUOTIENT_GROUP]);;

(* The quotient module in terms of cosets: its carrier and its zero, the     *)
(* operations on the cosets of the elements of the module, and when the      *)
(* coset of x is zero and when two cosets are equal.                         *)
let QUOTIENT_MODULE_CLAUSES = prove
 (`!r G (e:A->B->B) n.
        module r (G,e) /\ submodule r (G,e) n
        ==> group_carrier(FST(quotient_module (G,e) n)) =
              {right_coset G n x | x | x IN group_carrier G} /\
            group_id(FST(quotient_module (G,e) n)) = n /\
            (!x. x IN group_carrier G
                 ==> group_inv (FST(quotient_module (G,e) n))
                               (right_coset G n x) =
                     right_coset G n (group_inv G x)) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> group_mul (FST(quotient_module (G,e) n))
                         (right_coset G n x) (right_coset G n y) =
                       right_coset G n (group_mul G x y)) /\
            (!a x. a IN ring_carrier r /\ x IN group_carrier G
                   ==> SND(quotient_module (G,e) n) a (right_coset G n x) =
                       right_coset G n (e a x)) /\
            (!x. x IN group_carrier G
                 ==> (right_coset G n x = n <=> x IN n)) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> (right_coset G n x = right_coset G n y <=>
                        group_div G x y IN n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G /\ n subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[quotient_module; FST; SND] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; QUOTIENT_GROUP_INV; QUOTIENT_GROUP_MUL;
               RIGHT_COSET_EQ_SUBGROUP; RIGHT_COSET_EQ]);;

let TRIVIAL_QUOTIENT_MODULE_EQ = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ submodule r M n
        ==> (trivial_group(FST(quotient_module M n)) <=>
             n = group_carrier(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM; trivial_group; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G /\ n subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[quotient_module; FST; QUOTIENT_GROUP] THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  REWRITE_TAC[IN_SING; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `right_coset G n (y:B)`) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]];
    DISCH_THEN SUBST_ALL_TAC THEN X_GEN_TAC `z:B->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; CARRIER_SUBGROUP_OF];
      DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `group_id G:B` THEN
      CONV_TAC(RAND_CONV SYM_CONV) THEN
      ASM_SIMP_TAC[GROUP_ID; RIGHT_COSET_EQ_SUBGROUP; CARRIER_SUBGROUP_OF]]]);;

(* A scalar a kills a nonzero element of M/n exactly when it takes an        *)
(* element outside n into n.                                                 *)
let QUOTIENT_MODULE_ZERO_DIVISOR = prove
 (`!r G (e:A->B->B) n a.
        module r (G,e) /\ submodule r (G,e) n /\ a IN ring_carrier r
        ==> ((?x. x IN group_carrier(FST(quotient_module (G,e) n)) /\
                  ~(x = group_id(FST(quotient_module (G,e) n))) /\
                  SND(quotient_module (G,e) n) a x =
                  group_id(FST(quotient_module (G,e) n))) <=>
             (?z. z IN group_carrier G /\ ~(z IN n) /\ e a z IN n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G /\ n subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[quotient_module; FST; SND] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; EXISTS_IN_GSPEC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `~(right_coset G n (z:B) = n)` THEN
    UNDISCH_TAC
     `group_setmul G n (IMAGE ((e:A->B->B) a) (right_coset G n z)) = n`;
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MODULE_ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]);;

let QUOTIENT_MODULE_SMUL_TRIVIAL = prove
 (`!r G (e:A->B->B) n a.
        module r (G,e) /\ submodule r (G,e) n /\ a IN ring_carrier r /\
        (!x. x IN group_carrier G ==> e a x IN n)
        ==> !c. c IN group_carrier(FST(quotient_module (G,e) n))
                ==> SND(quotient_module (G,e) n) a c =
                    group_id(FST(quotient_module (G,e) n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[quotient_module; FST; SND] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MODULE_ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]);;

let QUOTIENT_MODULE_SUBMODULE_CORRESPONDENCE = prove
 (`!r G (e:A->B->B) n k.
        module r (G,e) /\ submodule r (G,e) n
        ==> (submodule r (quotient_module (G,e) n) k <=>
             ?i. submodule r (G,e) i /\ n SUBSET i /\
                 {x | x IN group_carrier G /\ right_coset G n x IN k} = i /\
                 IMAGE (right_coset G n) i = k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[quotient_module; submodule] THEN
  ASM_SIMP_TAC[QUOTIENT_SUBGROUP_CORRESPONDENCE] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `i:B->bool` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    EXISTS_TAC `i:B->bool` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    UNDISCH_TAC `(x:B) IN i` THEN EXPAND_TAC "i" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `right_coset G n ((e:A->B->B) a x) =
      group_setmul G n (IMAGE (e a) (right_coset G n x))`
    SUBST1_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `i:B->bool` STRIP_ASSUME_TAC) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `i:B->bool` THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "k" THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "k" THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Module homomorphisms. A homomorphism is a homomorphism of the groups that *)
(* commutes with the scalars; monomorphisms and epimorphisms are the         *)
(* homomorphisms that are monomorphisms and epimorphisms of the groups.      *)
(* module_isomorphisms r (M,N) (f,g) says that f and g are homomorphisms     *)
(* inverse to each other, as group_isomorphisms and ring_isomorphisms do; an *)
(* isomorphism is a homomorphism that has such an inverse, and               *)
(* isomorphic_module r (M,N) says that there is one. Over the integers the   *)
(* homomorphisms are those of the groups.                                    *)
(* ------------------------------------------------------------------------- *)

let module_homomorphism = new_definition
 `module_homomorphism (r:A ring)
        (M:B group#(A->B->B),N:C group#(A->C->C)) (f:B->C) <=>
        group_homomorphism (FST M,FST N) f /\
        !a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
              ==> f(SND M a x) = SND N a (f x)`;;

let MODULE_HOMOMORPHISM_PAIR = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module_homomorphism r ((G,e),(G',e')) f <=>
        group_homomorphism (G,G') f /\
        !a x. a IN ring_carrier r /\ x IN group_carrier G
              ==> f(e a x) = e' a (f x)`,
  REWRITE_TAC[module_homomorphism]);;

let module_monomorphism = new_definition
 `module_monomorphism (r:A ring)
        (M:B group#(A->B->B),N:C group#(A->C->C)) (f:B->C) <=>
        module_homomorphism r (M,N) f /\
        group_monomorphism (FST M,FST N) f`;;

let MODULE_MONOMORPHISM_PAIR = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module_monomorphism r ((G,e),(G',e')) f <=>
        module_homomorphism r ((G,e),(G',e')) f /\
        group_monomorphism (G,G') f`,
  REWRITE_TAC[module_monomorphism]);;

let module_epimorphism = new_definition
 `module_epimorphism (r:A ring)
        (M:B group#(A->B->B),N:C group#(A->C->C)) (f:B->C) <=>
        module_homomorphism r (M,N) f /\
        group_epimorphism (FST M,FST N) f`;;

let MODULE_EPIMORPHISM_PAIR = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module_epimorphism r ((G,e),(G',e')) f <=>
        module_homomorphism r ((G,e),(G',e')) f /\
        group_epimorphism (G,G') f`,
  REWRITE_TAC[module_epimorphism]);;

let module_isomorphisms = new_definition
 `module_isomorphisms (r:A ring)
        (M:B group#(A->B->B),N:C group#(A->C->C)) ((f:B->C),(g:C->B)) <=>
        module_homomorphism r (M,N) f /\
        module_homomorphism r (N,M) g /\
        (!x. x IN group_carrier(FST M) ==> g(f x) = x) /\
        (!y. y IN group_carrier(FST N) ==> f(g y) = y)`;;

let MODULE_ISOMORPHISMS_PAIR = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f g.
        module_isomorphisms r ((G,e),(G',e')) (f,g) <=>
        module_homomorphism r ((G,e),(G',e')) f /\
        module_homomorphism r ((G',e'),(G,e)) g /\
        (!x. x IN group_carrier G ==> g(f x) = x) /\
        (!y. y IN group_carrier G' ==> f(g y) = y)`,
  REWRITE_TAC[module_isomorphisms]);;

let module_isomorphism = new_definition
 `module_isomorphism (r:A ring)
        (M:B group#(A->B->B),N:C group#(A->C->C)) (f:B->C) <=>
        ?g. module_isomorphisms r (M,N) (f,g)`;;

let MODULE_ISOMORPHISM_PAIR = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module_isomorphism r ((G,e),(G',e')) f <=>
        ?g. module_isomorphisms r ((G,e),(G',e')) (f,g)`,
  REWRITE_TAC[module_isomorphism]);;

let isomorphic_module = new_definition
 `isomorphic_module (r:A ring)
        (M:B group#(A->B->B),N:C group#(A->C->C)) <=>
        ?f. module_isomorphism r (M,N) f`;;

let ISOMORPHIC_MODULE_PAIR = prove
 (`!r G (e:A->B->B) G' (e':A->C->C).
        isomorphic_module r ((G,e),(G',e')) <=>
        ?f. module_isomorphism r ((G,e),(G',e')) f`,
  REWRITE_TAC[isomorphic_module]);;

let MODULE_HOMOMORPHISM_ALT = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
     module_homomorphism r ((G,e),(G',e')) f <=>
        (!x. x IN group_carrier G ==> f x IN group_carrier G') /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> f(group_mul G x y) = group_mul G' (f x) (f y)) /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier G
               ==> f(e a x) = e' a (f x))`,
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; CONJ_ASSOC]);;

let MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module_homomorphism r ((G,e),(G',e')) f
        ==> group_homomorphism (G,G') f`,
  SIMP_TAC[module_homomorphism]);;

let MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) f.
        module_homomorphism r (M,M') f
        ==> group_homomorphism (FST M,FST M') f`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]);;

let MODULE_HOMOMORPHISM_SMUL = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module_homomorphism r ((G,e),(G',e')) f
        ==> !a x. a IN ring_carrier r /\ x IN group_carrier G
                  ==> f(e a x) = e' a (f x)`,
  SIMP_TAC[module_homomorphism]);;

let MODULE_HOMOMORPHISM_IN_CARRIER = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_homomorphism r (M,N) f
        ==> !x. x IN group_carrier(FST M) ==> f x IN group_carrier(FST N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[]);;

(* What a homomorphism preserves, in one theorem: the carrier, the zero,     *)
(* negatives, sums and scalar multiples; and the same for an endomorphism.   *)
let MODULE_HOMOMORPHISM_GROUP_FACTS = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module_homomorphism r ((G,e),(G',e')) f
        ==> (!x. x IN group_carrier G ==> f x IN group_carrier G') /\
            f(group_id G) = group_id G' /\
            (!x. x IN group_carrier G
                 ==> f(group_inv G x) = group_inv G' (f x)) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> f(group_mul G x y) = group_mul G' (f x) (f y)) /\
            (!a x. a IN ring_carrier r /\ x IN group_carrier G
                   ==> f(e a x) = e' a (f x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_ALT]) THEN
  ASM_SIMP_TAC[]);;

let MODULE_ENDOMORPHISM_GROUP_FACTS = prove
 (`!r G (e:A->B->B) f.
        module_homomorphism r ((G,e),(G,e)) f
        ==> (!x. x IN group_carrier G ==> f x IN group_carrier G) /\
            f(group_id G) = group_id G /\
            (!x. x IN group_carrier G
                 ==> f(group_inv G x) = group_inv G (f x)) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> f(group_mul G x y) = group_mul G (f x) (f y)) /\
            (!a x. a IN ring_carrier r /\ x IN group_carrier G
                   ==> f(e a x) = e a (f x))`,
  REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC MODULE_HOMOMORPHISM_GROUP_FACTS);;

let MODULE_HOMOMORPHISM_GROUP_SUM_SMUL = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f b (a:B->A).
        module r (G,e) /\ module r (G',e') /\
        module_homomorphism r ((G,e),(G',e')) f /\
        FINITE b /\ b SUBSET group_carrier G /\
        (!y. y IN b ==> a y IN ring_carrier r)
        ==> f(group_sum G b (\y. e (a y) y)) =
            group_sum G' b (\y. e' (a y) (f y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(G:B group) /\ abelian_group(G':C group)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `G':C group`; `f:B->C`; `b:B->bool`;
                 `\y:B. (e:A->B->B) (a y) y`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!y:B. y IN b ==> y IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN MODULE_ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
  ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_ID = prove
 (`!r (M:B group#(A->B->B)). module_homomorphism r (M,M) (\x. x)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM_ID]);;

let MODULE_HOMOMORPHISM_COMPOSE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
        module_homomorphism r (M,N) f /\
        module_homomorphism r (N,P) g
        ==> module_homomorphism r (M,P) (g o f)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[module_homomorphism] THEN REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE];
    RULE_ASSUM_TAC(REWRITE_RULE
     [group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[o_THM]]);;

let MODULE_HOMOMORPHISM_COMPOSE_ALT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
        module_homomorphism r (M,N) f /\ module_homomorphism r (N,P) g
        ==> module_homomorphism r (M,P) (\x. g(f x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM o_DEF] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `N:C group#(A->C->C)` THEN ASM_REWRITE_TAC[]);;

let MODULE_HOMOMORPHISM_EQ = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f f'.
        module r (G,e) /\ module_homomorphism r ((G,e),(G',e')) f /\
        (!x. x IN group_carrier G ==> f' x = f x)
        ==> module_homomorphism r ((G,e),(G',e')) f'`,
  REWRITE_TAC[module_homomorphism] THEN REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_EQ]; MODULE_ASM_SIMP_TAC[]]);;

let MODULE_HOMOMORPHISM_EQ_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f f'.
        module r M /\ module_homomorphism r (M,N) f /\
        (!x. x IN group_carrier(FST M) ==> f' x = f x)
        ==> module_homomorphism r (M,N) f'`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN EXISTS_TAC `f:B->C` THEN
  ASM_REWRITE_TAC[]);;

let MODULE_HOMOMORPHISM_RESTRICTION = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M
        ==> (module_homomorphism r (M,N)
                (RESTRICTION (group_carrier(FST M)) f) <=>
             module_homomorphism r (M,N) f)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM_RESTRICTION] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL) THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED]);;

let MODULE_HOMOMORPHISM_SOURCE_EQ = prove
 (`!r (M:B group#(A->B->B)) M' (N:C group#(A->C->C)) f.
        FST M' = FST M /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
               ==> SND M' a x = SND M a x)
        ==> (module_homomorphism r (M',N) f <=>
             module_homomorphism r (M,N) f)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[module_homomorphism]);;

let MODULE_HOMOMORPHISM_TARGET_EQ = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) N' f.
        FST N' = FST N /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier(FST N)
               ==> SND N' a y = SND N a y)
        ==> (module_homomorphism r (M,N') f <=>
             module_homomorphism r (M,N) f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_homomorphism] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  EQ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_INTEGER_RING = prove
 (`!(M:B group#(int->B->B)) (N:C group#(int->C->C)) f.
        module integer_ring M /\ module integer_ring N /\
        group_homomorphism (FST M,FST N) f
        ==> module_homomorphism integer_ring (M,N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; module_homomorphism; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`G:B group`; `e:int->B->B`; `G':C group`; `e':int->C->C`; `f:B->C`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`n:int`; `x:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:B->C) x IN group_carrier G'` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; IN_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP MODULE_INTEGER_RING_UNIQUE
   (ASSUME `module integer_ring (G:B group,e:int->B->B)`);
   MATCH_MP MODULE_INTEGER_RING_UNIQUE
   (ASSUME `module integer_ring (G':C group,e':int->C->C)`)] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_ZPOW]);;

let MODULE_HOMOMORPHISM_ZMODULE = prove
 (`!G (H:B group) (f:A->B).
        module_homomorphism integer_ring (zmodule G,zmodule H) f <=>
        group_homomorphism (G,H) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zmodule; module_homomorphism] THEN
  SMT_TAC[GROUP_HOMOMORPHISM_ZPOW]);;

(* ------------------------------------------------------------------------- *)
(* Operations on homomorphisms. The zero map and the pointwise sums,         *)
(* negatives, differences and finite sums of homomorphisms into a module are *)
(* homomorphisms. So are the multiplication by a scalar, the multiplication  *)
(* by an element of an algebra, a |-> a x on the ring as a module over       *)
(* itself, and x |-> f(x) d for a functional f and an element d.             *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_ZERO = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)).
        module r P ==> module_homomorphism r (M,P) (\x. group_id(FST P))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; module_homomorphism; GROUP_HOMOMORPHISM;
              SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MODULE_ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID]);;

let MODULE_HOMOMORPHISM_GROUP_MUL = prove
 (`!r G (e:A->B->B) P (g:A->C->C) f1 f2.
        module r (P,g) /\
        module_homomorphism r ((G,e),(P,g)) f1 /\
        module_homomorphism r ((G,e),(P,g)) f2
        ==> module_homomorphism r ((G,e),(P,g))
                                  (\x. group_mul P (f1 x) (f2 x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL THEN
    ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP;
                  MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM];
    RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    MODULE_ASM_SIMP_TAC[]]);;

let MODULE_HOMOMORPHISM_GROUP_MUL_GEN = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) f1 f2.
        module r P /\
        module_homomorphism r (M,P) f1 /\ module_homomorphism r (M,P) f2
        ==> module_homomorphism r (M,P)
                                  (\x. group_mul (FST P) (f1 x) (f2 x))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL THEN
    ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP;
                  MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM];
    RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    MODULE_ASM_SIMP_TAC[]]);;

let MODULE_HOMOMORPHISM_GROUP_INV = prove
 (`!r G (e:A->B->B) P (g:A->C->C) f.
        module r (P,g) /\ module_homomorphism r ((G,e),(P,g)) f
        ==> module_homomorphism r ((G,e),(P,g)) (\x. group_inv P (f x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_homomorphism] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `(\x:B. group_inv (P:C group) (f x)) = group_inv P o f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `P:C group` THEN
    ASM_REWRITE_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION] THEN
    ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[MODULE_SMUL_INV; group_homomorphism; SUBSET; IN_IMAGE]]);;

let MODULE_HOMOMORPHISM_GROUP_INV_GEN = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) f.
        module r P /\ module_homomorphism r (M,P) f
        ==> module_homomorphism r (M,P) (\x. group_inv (FST P) (f x))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; MODULE_HOMOMORPHISM_GROUP_INV]);;

let MODULE_HOMOMORPHISM_GROUP_DIV = prove
 (`!r (G:B group) (e:A->B->B) (P:C group) (g:A->C->C) f1 f2.
        module r (P,g) /\
        module_homomorphism r ((G,e),(P,g)) f1 /\
        module_homomorphism r ((G,e),(P,g)) f2
        ==> module_homomorphism r ((G,e),(P,g))
                                  (\x. group_div P (f1 x) (f2 x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_div] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_INV THEN ASM_REWRITE_TAC[]);;

let MODULE_HOMOMORPHISM_GROUP_DIV_GEN = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) f1 f2.
        module r P /\
        module_homomorphism r (M,P) f1 /\ module_homomorphism r (M,P) f2
        ==> module_homomorphism r (M,P)
                                  (\x. group_div (FST P) (f1 x) (f2 x))`,
  REWRITE_TAC[FORALL_PAIR_THM; MODULE_HOMOMORPHISM_GROUP_DIV]);;

let MODULE_HOMOMORPHISM_GROUP_SUM_POINTWISE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (u:I->B->C) s.
        module r N /\ FINITE s /\
        (!i. i IN s ==> module_homomorphism r (M,N) (u i))
        ==> module_homomorphism r (M,N) (\y. group_sum (FST N) s (\i. u i y))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `u:I->B->C`; `s:I->bool`] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_PAIR; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; GROUP_SUM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum H s (\i. group_mul H ((u:I->B->C) i x) (u i y))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN ASM_SIMP_TAC[FINITE_RESTRICT]];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum H s (\i. (e':A->C->C) a ((u:I->B->C) i x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `H:C group`; `e':A->C->C`; `a:A`;
                     `s:I->bool`; `\i. (u:I->B->C) i x`]
        MODULE_SMUL_GROUP_SUM) THEN
      ASM_SIMP_TAC[FINITE_RESTRICT]]]);;

(* The endomorphisms of a module are closed under the operations of a ring:  *)
(* zero, identity, negatives, sums and composites, each restricted to the    *)
(* carrier.                                                                  *)
let MODULE_ENDOMORPHISM_OPERATIONS = prove
 (`!r G (e:A->B->B) f g.
        module r (G,e) /\
        module_homomorphism r ((G,e),(G,e)) f /\
        module_homomorphism r ((G,e),(G,e)) g
        ==> module_homomorphism r ((G,e),(G,e))
              (RESTRICTION (group_carrier G) (\x. group_id G)) /\
            module_homomorphism r ((G,e),(G,e))
              (RESTRICTION (group_carrier G) (\x. x)) /\
            module_homomorphism r ((G,e),(G,e))
              (RESTRICTION (group_carrier G) (\x. group_inv G (f x))) /\
            module_homomorphism r ((G,e),(G,e))
              (RESTRICTION (group_carrier G)
                 (\x. group_mul G (f x) (g x))) /\
            module_homomorphism r ((G,e),(G,e))
              (RESTRICTION (group_carrier G) (\x. f(g x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULE_HOMOMORPHISM_ALT] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_INV; GROUP_ID] THEN
  MODULE_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_ID; GROUP_MUL_LID] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL; GROUP_INV]);;

let MODULE_HOMOMORPHISM_SCALAR = prove
 (`!r G (e:A->B->B) a.
        module r (G,e) /\ a IN ring_carrier r
        ==> module_homomorphism r ((G,e),(G,e)) (e a)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  MODULE_ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`b:A`; `x:B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th)]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_REWRITE_TAC[]);;

let MODULE_HOMOMORPHISM_SCALAR_GEN = prove
 (`!r (M:B group#(A->B->B)) a.
        module r M /\ a IN ring_carrier r
        ==> module_homomorphism r (M,M) (SND M a)`,
  REWRITE_TAC[FORALL_PAIR_THM; MODULE_HOMOMORPHISM_SCALAR]);;

let MODULE_HOMOMORPHISM_RING_MODULE_SMUL = prove
 (`!r (M:B group#(A->B->B)) m.
        module r M /\ m IN group_carrier(FST M)
        ==> module_homomorphism r (ring_module r,M) (\a. SND M a m)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `m:B`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[ring_module; module_homomorphism; group_homomorphism;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  MODULE_ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_RANK_ONE = prove
 (`!r G (e:A->B->B) H (e':A->C->C) f d.
        module r (H,e') /\
        module_homomorphism r ((G,e),ring_module r) f /\ d IN group_carrier H
        ==> module_homomorphism r ((G,e),(H,e')) (\x. e' (f x) d)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_module; module_homomorphism; GROUP_HOMOMORPHISM;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `e':A->C->C`] MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `e':A->C->C`] MODULE_ADD_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `e':A->C->C`] MODULE_MUL_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_ALGEBRA_MODULE_MUL = prove
 (`!r s (h:A->C) t.
        ring_homomorphism(r,s) h /\ t IN ring_carrier s
        ==> module_homomorphism r
             (algebra_module (r,s) h,algebra_module (r,s) h) (ring_mul s t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[algebra_module; module_homomorphism; GROUP_HOMOMORPHISM;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Monomorphisms and epimorphisms. A monomorphism is a homomorphism with     *)
(* trivial kernel, that is, one that is injective on the carrier, and an     *)
(* epimorphism is a homomorphism whose image is the carrier of the target.   *)
(* The image of a module under an epimorphism is a module. The inclusion of  *)
(* the module on a subset is a monomorphism, and the projection of a module  *)
(* onto a quotient is an epimorphism.                                        *)
(* ------------------------------------------------------------------------- *)

let MODULE_MONOMORPHISM_ID = prove
 (`!r (M:B group#(A->B->B)). module_monomorphism r (M,M) (\x. x)`,
  REWRITE_TAC[module_monomorphism; MODULE_HOMOMORPHISM_ID;
              GROUP_MONOMORPHISM_ID]);;

let MODULE_EPIMORPHISM_ID = prove
 (`!r (M:B group#(A->B->B)). module_epimorphism r (M,M) (\x. x)`,
  REWRITE_TAC[module_epimorphism; MODULE_HOMOMORPHISM_ID;
              GROUP_EPIMORPHISM_ID]);;

let MODULE_MONOMORPHISM_COMPOSE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
        module_monomorphism r (M,N) f /\ module_monomorphism r (N,P) g
        ==> module_monomorphism r (M,P) (g o f)`,
  REWRITE_TAC[module_monomorphism] THEN
  MESON_TAC[MODULE_HOMOMORPHISM_COMPOSE; GROUP_MONOMORPHISM_COMPOSE]);;

let MODULE_EPIMORPHISM_COMPOSE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
        module_epimorphism r (M,N) f /\ module_epimorphism r (N,P) g
        ==> module_epimorphism r (M,P) (g o f)`,
  REWRITE_TAC[module_epimorphism] THEN
  MESON_TAC[MODULE_HOMOMORPHISM_COMPOSE; GROUP_EPIMORPHISM_COMPOSE]);;

let MODULE_MONOMORPHISM_IMP_GROUP_MONOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_monomorphism r (M,N) f ==> group_monomorphism(FST M,FST N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; module_monomorphism; FST] THEN SIMP_TAC[]);;

let MODULE_EPIMORPHISM_IMP_GROUP_EPIMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_epimorphism r (M,N) f ==> group_epimorphism(FST M,FST N) f`,
  SIMP_TAC[module_epimorphism]);;

let MODULE_MONOMORPHISM_INJECTIVE = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) f.
        module_monomorphism r (M,M') f <=>
        module_homomorphism r (M,M') f /\
        !x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M) /\
              f x = f y
              ==> x = y`,
  REWRITE_TAC[FORALL_PAIR_THM; module_monomorphism; group_monomorphism;
              FST] THEN
  SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]);;

let MODULE_MONOMORPHISM_IMP_HOMOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_monomorphism r (M,N) f ==> module_homomorphism r (M,N) f`,
  SIMP_TAC[MODULE_MONOMORPHISM_INJECTIVE]);;

let MODULE_MONOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) f.
        module_monomorphism r (M,M') f <=>
        module_homomorphism r (M,M') f /\
        group_kernel (FST M,FST M') f = {group_id(FST M)}`,
  REWRITE_TAC[module_monomorphism; GROUP_MONOMORPHISM] THEN
  MESON_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN]);;

let MODULE_MONOMORPHISM_ALT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_monomorphism r (M,N) f <=>
        module_homomorphism r (M,N) f /\
        !x. x IN group_carrier(FST M) /\ f x = group_id(FST N)
            ==> x = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; module_monomorphism; FST] THEN
  SMT_TAC[GROUP_MONOMORPHISM_ALT;
            MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]);;

let MODULE_MONOMORPHISM_INCLUSION = prove
 (`!r (M:B group#(A->B->B)) s.
        module_monomorphism r (module_on M s,M) (\x. x)`,
  REWRITE_TAC[FORALL_PAIR_THM; module_on; FST; SND; module_monomorphism;
              module_homomorphism; GROUP_MONOMORPHISM_INCLUSION;
              GROUP_HOMOMORPHISM_INCLUSION]);;

let MODULE_EPIMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) f.
        module_epimorphism r (M,M') f <=>
        module_homomorphism r (M,M') f /\
        group_image (FST M,FST M') f = group_carrier(FST M')`,
  REWRITE_TAC[module_epimorphism; GROUP_EPIMORPHISM] THEN
  MESON_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN]);;

let MODULE_EPIMORPHISM_SURJECTIVE = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) f.
        module_epimorphism r (M,M') f <=>
        module_homomorphism r (M,M') f /\
        IMAGE f (group_carrier(FST M)) = group_carrier(FST M')`,
  REWRITE_TAC[MODULE_EPIMORPHISM; group_image]);;

let MODULE_EPIMORPHISM_IMP_HOMOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_epimorphism r (M,N) f ==> module_homomorphism r (M,N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; module_epimorphism] THEN SIMP_TAC[]);;

let MODULE_EPIMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module_epimorphism r (M,N) f ==> module r N`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->C`] THEN
  REWRITE_TAC[module_epimorphism; module_homomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group (H:C group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_EPIMORPHIC_IMAGE; MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[module_def] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  FIRST_X_ASSUM(ASSUME_TAC o GSYM o check (is_forall o concl)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GSYM o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REPEAT STRIP_TAC THEN
  MODULE_ASM_SIMP_TAC[GROUP_MUL; RING_ADD; RING_MUL; RING_1; FUN_IN_IMAGE]);;

let TRIVIAL_MODULE_EPIMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_epimorphism r (M,N) f /\ trivial_group(FST M)
        ==> trivial_group(FST N)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; module_epimorphism] THEN
  MESON_TAC[GROUP_EPIMORPHISM_FROM_TRIVIAL_GROUP]);;

let MODULE_EPIMORPHISM_RIGHT_COSET = prove
 (`!r G (e:A->B->B) n.
        module r (G,e) /\ submodule r (G,e) n
        ==> module_epimorphism r ((G,e),quotient_module (G,e) n)
                                (right_coset G n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  REWRITE_TAC[quotient_module; module_epimorphism; module_homomorphism] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET; group_epimorphism;
               QUOTIENT_GROUP; SIMPLE_IMAGE; ETA_AX] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Isomorphisms. Out of a module M a homomorphism with an inverse map has an *)
(* inverse homomorphism, so the isomorphisms out of M are the homomorphisms  *)
(* that are isomorphisms of the groups, that is, the homomorphisms that are  *)
(* injective on the carrier of M and map it onto the carrier of the target.  *)
(* For a pair M that is not closed under the scalars this can fail, hence    *)
(* the hypothesis module r M of these theorems.                              *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISMS_SYM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g.
        module_isomorphisms r (M,N) (f,g) <=>
        module_isomorphisms r (N,M) (g,f)`,
  REWRITE_TAC[module_isomorphisms] THEN MESON_TAC[]);;

let MODULE_ISOMORPHISMS_IMP_ISOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g.
        module_isomorphisms r (M,N) (f,g) ==> module_isomorphism r (M,N) f`,
  REWRITE_TAC[module_isomorphism] THEN MESON_TAC[]);;

let MODULE_ISOMORPHISMS_IMP_ISOMORPHISM_ALT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g.
        module_isomorphisms r (M,N) (f,g) ==> module_isomorphism r (N,M) g`,
  MESON_TAC[MODULE_ISOMORPHISMS_SYM; MODULE_ISOMORPHISMS_IMP_ISOMORPHISM]);;

let MODULE_ISOMORPHISMS = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g.
        module r M
        ==> (module_isomorphisms r (M,N) (f,g) <=>
             module_homomorphism r (M,N) f /\
             (!x. x IN group_carrier(FST M) ==> g(f x) = x) /\
             (!y. y IN group_carrier(FST N)
                  ==> g y IN group_carrier(FST M) /\ f(g y) = y))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->C`; `g:C->B`] THEN
  DISCH_TAC THEN REWRITE_TAC[module_isomorphisms; module_homomorphism] THEN
  MATCH_MP_TAC(TAUT
   `(p /\ q /\ r /\ s <=> p /\ r /\ s') /\ (p /\ r /\ s' /\ a ==> b)
    ==> ((p /\ a) /\ (q /\ b) /\ r /\ s <=> (p /\ a) /\ r /\ s')`) THEN
  REWRITE_TAC[REWRITE_RULE[group_isomorphisms] GROUP_ISOMORPHISMS] THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`a:A`; `y:C`] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `(g:C->B)(f((e:A->B->B) a (g(y:C))))` THEN
  CONJ_TAC THENL [AP_TERM_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]));;

let MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_isomorphism r (M,N) f ==> group_isomorphism(FST M,FST N) f`,
  REWRITE_TAC[module_isomorphism; module_isomorphisms; module_homomorphism;
              group_isomorphism; group_isomorphisms] THEN
  MESON_TAC[]);;

let MODULE_MONOMORPHISM_EPIMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M
        ==> (module_monomorphism r (M,N) f /\ module_epimorphism r (M,N) f <=>
             module_isomorphism r (M,N) f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_monomorphism; module_epimorphism] THEN
  REWRITE_TAC[TAUT `(p /\ q) /\ (p /\ r) <=> p /\ q /\ r`] THEN
  REWRITE_TAC[GROUP_MONOMORPHISM_EPIMORPHISM] THEN
  REWRITE_TAC[module_isomorphism; group_isomorphism] THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISMS; GROUP_ISOMORPHISMS] THEN
  REWRITE_TAC[module_homomorphism] THEN MESON_TAC[]);;

let MODULE_ISOMORPHISM_GROUP_ISOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) f.
        module r M
        ==> (module_isomorphism r (M,M') f <=>
             module_homomorphism r (M,M') f /\
             group_isomorphism (FST M,FST M') f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_isomorphism; group_isomorphism] THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISMS; GROUP_ISOMORPHISMS] THEN
  REWRITE_TAC[module_homomorphism] THEN MESON_TAC[]);;

let MODULE_ISOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) f.
        module r M
        ==> (module_isomorphism r (M,M') f <=>
             module_homomorphism r (M,M') f /\
             IMAGE f (group_carrier(FST M)) = group_carrier(FST M') /\
             (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M) /\
                    f x = f y
                    ==> x = y))`,
  SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM; GROUP_ISOMORPHISM] THEN
  REWRITE_TAC[module_homomorphism] THEN CONV_TAC TAUT);;

let MODULE_ISOMORPHISM_KERNEL_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module_homomorphism r (M,N) f /\
        (!x. x IN group_carrier(FST M) /\ f x = group_id(FST N)
             ==> x = group_id(FST M)) /\
        (!y. y IN group_carrier(FST N)
             ==> ?x. x IN group_carrier(FST M) /\ f x = y)
        ==> module_isomorphism r (M,N) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM] THEN
  ASM_REWRITE_TAC[GSYM GROUP_MONOMORPHISM_EPIMORPHISM;
                  GROUP_MONOMORPHISM_ALT; group_epimorphism] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM SET_TAC[]);;

let MODULE_ISOMORPHISM_IMP_HOMOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) f.
        module_isomorphism r (M,M') f ==> module_homomorphism r (M,M') f`,
  REWRITE_TAC[module_isomorphism; module_isomorphisms] THEN MESON_TAC[]);;

let MODULE_ISOMORPHISMS_ISOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g.
        module_isomorphisms r (M,N) (f,g) <=>
        module_isomorphism r (M,N) f /\
        module_isomorphism r (N,M) g /\
        (!x. x IN group_carrier(FST M) ==> g(f x) = x) /\
        (!y. y IN group_carrier(FST N) ==> f(g y) = y)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [MESON_TAC[module_isomorphisms; MODULE_ISOMORPHISMS_IMP_ISOMORPHISM;
              MODULE_ISOMORPHISMS_IMP_ISOMORPHISM_ALT];
    SIMP_TAC[module_isomorphisms] THEN
    MESON_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]]);;

let MODULE_ISOMORPHISM_IMP_EPIMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_isomorphism r (M,N) f ==> module_epimorphism r (M,N) f`,
  REWRITE_TAC[module_epimorphism] THEN
  MESON_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM;
            MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM;
            GROUP_ISOMORPHISM_IMP_EPIMORPHISM]);;

let MODULE_ISOMORPHISM_IMP_MONOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_isomorphism r (M,N) f ==> module_monomorphism r (M,N) f`,
  REWRITE_TAC[module_monomorphism] THEN
  MESON_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM;
            MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM;
            GROUP_ISOMORPHISM_IMP_MONOMORPHISM]);;

let MODULE_ISOMORPHISMS_ID = prove
 (`!r (M:B group#(A->B->B)).
        module_isomorphisms r (M,M) ((\x. x),(\x. x))`,
  REWRITE_TAC[module_isomorphisms; MODULE_HOMOMORPHISM_ID]);;

let MODULE_ISOMORPHISM_ID = prove
 (`!r (M:B group#(A->B->B)). module_isomorphism r (M,M) (\x. x)`,
  REWRITE_TAC[module_isomorphism] THEN MESON_TAC[MODULE_ISOMORPHISMS_ID]);;

let MODULE_ISOMORPHISM_I = prove
 (`!r (M:B group#(A->B->B)). module_isomorphism r (M,M) I`,
  REWRITE_TAC[I_DEF; MODULE_ISOMORPHISM_ID]);;

let MODULE_ISOMORPHISMS_COMPOSE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
     f1 f2 g1 g2.
        module_isomorphisms r (M,N) (f1,g1) /\
        module_isomorphisms r (N,P) (f2,g2)
        ==> module_isomorphisms r (M,P) (f2 o f1,g1 o g2)`,
  REWRITE_TAC[module_isomorphisms; o_THM] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[MODULE_HOMOMORPHISM_COMPOSE;
                MODULE_HOMOMORPHISM_IN_CARRIER]);;

let MODULE_ISOMORPHISM_COMPOSE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
        module_isomorphism r (M,N) f /\
        module_isomorphism r (N,P) g
        ==> module_isomorphism r (M,P) (g o f)`,
  REWRITE_TAC[module_isomorphism] THEN
  MESON_TAC[MODULE_ISOMORPHISMS_COMPOSE]);;

let MODULE_ISOMORPHISM_EQ = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f f'.
        module r (G,e) /\ module_isomorphism r ((G,e),(G',e')) f /\
        (!x. x IN group_carrier G ==> f' x = f x)
        ==> module_isomorphism r ((G,e),(G',e')) f'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP MODULE_ISOMORPHISM_GROUP_ISOMORPHISM th]) THEN
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[MODULE_HOMOMORPHISM_EQ];
    ASM_MESON_TAC[GROUP_ISOMORPHISM_EQ]]);;

let MODULE_ISOMORPHISM_INVERSE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f g.
        module r (G,e) /\
        module_isomorphism r ((G,e),(G',e')) f /\
        (!y. y IN group_carrier G' ==> g y IN group_carrier G /\ f(g y) = y)
        ==> module_isomorphism r ((G',e'),(G,e)) g /\
            (!x. x IN group_carrier G ==> g(f x) = x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_isomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `g':C->B` MP_TAC) ASSUME_TAC)) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP MODULE_ISOMORPHISMS th]) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; DISCH_TAC] THEN
  EXISTS_TAC `f:B->C` THEN ONCE_REWRITE_TAC[MODULE_ISOMORPHISMS_SYM] THEN
  FIRST_ASSUM(fun th -> ASM_REWRITE_TAC[MATCH_MP MODULE_ISOMORPHISMS th]));;

(* The inverse of an isomorphism f as a choice term: the map                 *)
(* y |-> @x. x IN group_carrier G /\ f x = y takes the carrier of the target *)
(* back, and is inverse to f on the carriers.                                *)
let MODULE_ISOMORPHISM_CHOICE_INVERSE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module_isomorphism r ((G,e),(G',e')) f
        ==> (!x. x IN group_carrier G ==> f x IN group_carrier G') /\
            (!y. y IN group_carrier G'
                 ==> (@x. x IN group_carrier G /\ f x = y) IN
                     group_carrier G /\
                     f(@x. x IN group_carrier G /\ f x = y) = y) /\
            (!x. x IN group_carrier G
                 ==> (@x'. x' IN group_carrier G /\ f x' = f x) = x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
    ASM SET_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    ASM_MESON_TAC[]]);;

let MODULE_ISOMORPHISM_INVERSE_EXISTS = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module_isomorphism r ((G,e),(G',e')) f
        ==> ?g. module_isomorphism r ((G',e'),(G,e)) g /\
                (!x. x IN group_carrier G ==> g(f x) = x) /\
                (!y. y IN group_carrier G' ==> f(g y) = y)`,
  REWRITE_TAC[module_isomorphism] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:C->B` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[MODULE_ISOMORPHISMS_SYM];
    POP_ASSUM MP_TAC THEN SIMP_TAC[module_isomorphisms; FST]]);;

let MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_isomorphism r (M,N) f
        ==> ?g. module_isomorphism r (N,M) g /\
                (!x. x IN group_carrier(FST M) ==> g(f x) = x) /\
                (!y. y IN group_carrier(FST N) ==> f(g y) = y)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_INVERSE_EXISTS THEN ASM_REWRITE_TAC[]);;

let MODULE_ISOMORPHISM_FROM_INVERSE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g.
        module r M /\ module_homomorphism r (M,N) f /\
        (!y. y IN group_carrier(FST N)
             ==> g y IN group_carrier(FST M) /\ f(g y) = y) /\
        (!x. x IN group_carrier(FST M) ==> g(f x) = x)
        ==> module_isomorphism r (M,N) f /\ module_isomorphism r (N,M) g`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISMS_IMP_ISOMORPHISM;
    MATCH_MP_TAC MODULE_ISOMORPHISMS_IMP_ISOMORPHISM_ALT] THENL
   [EXISTS_TAC `g:C->B`; EXISTS_TAC `f:B->C`] THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISMS]);;

let MODULE_ISOMORPHISM_FROM_COMPOSITES = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g.
        module_homomorphism r (M,N) f /\ module_homomorphism r (N,M) g /\
        module_isomorphism r (M,M) (\x. g(f x)) /\
        module_isomorphism r (N,N) (\y. f(g y))
        ==> module_isomorphism r (M,N) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_isomorphism; module_isomorphisms] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:B->B` STRIP_ASSUME_TAC)
                    (X_CHOOSE_THEN `v:C->C` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `(u:B->B) o (g:C->B)` THEN ASM_REWRITE_TAC[o_THM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)) THEN
  ASM_MESON_TAC[]);;

let MODULE_ISOMORPHISM_CANCEL_LEFT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
     f g h.
        module_homomorphism r (M,N) f /\
        module_isomorphism r (N,P) g /\ module_isomorphism r (M,P) h /\
        (!x. x IN group_carrier(FST M) ==> g(f x) = h x)
        ==> module_isomorphism r (M,N) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_isomorphism; module_isomorphisms] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `g':D->C` STRIP_ASSUME_TAC) (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `h':D->B` STRIP_ASSUME_TAC) ASSUME_TAC))) THEN
  EXISTS_TAC `(h':D->B) o (g:C->D)` THEN ASM_REWRITE_TAC[o_THM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)) THEN
  ASM_MESON_TAC[]);;

let MODULE_ISOMORPHISM_CANCEL_RIGHT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
     f u h.
        module r P /\
        module_isomorphism r (P,M) u /\ module_isomorphism r (P,N) h /\
        (!z. z IN group_carrier(FST P) ==> f(u z) = h z)
        ==> module_isomorphism r (M,N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `K:D group`; `e'':A->D->D`; `f:B->C`; `u:D->B`; `h:D->C`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `module r (G:B group,e:A->B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE; MODULE_ISOMORPHISM_IMP_EPIMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `K:D group`; `e'':A->D->D`; `G:B group`;
                 `e:A->B->B`; `u:D->B`] MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u':B->D` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_EQ THEN
  EXISTS_TAC `(h:D->C) o (u':B->D)` THEN ASM_REWRITE_TAC[o_THM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(K:D group,(e'':A->D->D))` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u':B->D) y IN group_carrier K` ASSUME_TAC THENL
     [UNDISCH_TAC `module_isomorphism (r:A ring)
                    ((G,(e:A->B->B)),(K,(e'':A->D->D))) (u':B->D)` THEN
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
      REWRITE_TAC[module_homomorphism;
                  group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      TRANS_TAC EQ_TRANS `(f:B->C)(u((u':B->D) y))` THEN CONJ_TAC THENL
       [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]]);;

let MODULE_ISOMORPHISM_ZMODULE = prove
 (`!G (H:B group) (f:A->B).
        module_isomorphism integer_ring (zmodule G,zmodule H) f <=>
        group_isomorphism (G,H) f`,
  REWRITE_TAC[module_isomorphism; module_isomorphisms; ZMODULE;
              MODULE_HOMOMORPHISM_ZMODULE; group_isomorphism;
              group_isomorphisms]);;

(* ------------------------------------------------------------------------- *)
(* Isomorphic modules. Isomorphism of modules is an equivalence, with        *)
(* ISOMORPHIC_MODULE_TRANS_TAC tm as the TRANS_TAC for it. What is           *)
(* isomorphic to a module is a module, isomorphic modules have isomorphic    *)
(* groups, and a module has an isomorphic copy on any set of the cardinality *)
(* of its carrier.                                                           *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_IMP_ISOMORPHIC = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_isomorphism r (M,N) f ==> isomorphic_module r (M,N)`,
  REWRITE_TAC[FORALL_PAIR_THM; isomorphic_module] THEN MESON_TAC[]);;

let ISOMORPHIC_MODULE_REFL = prove
 (`!r (M:B group#(A->B->B)). isomorphic_module r (M,M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[isomorphic_module] THEN MESON_TAC[MODULE_ISOMORPHISM_ID]);;

let ISOMORPHIC_MODULE_SYM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        isomorphic_module r (M,N) <=> isomorphic_module r (N,M)`,
  REWRITE_TAC[isomorphic_module; module_isomorphism] THEN
  MESON_TAC[MODULE_ISOMORPHISMS_SYM]);;

let ISOMORPHIC_MODULE_TRANS = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)).
        isomorphic_module r (M,N) /\ isomorphic_module r (N,P)
        ==> isomorphic_module r (M,P)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REWRITE_TAC[isomorphic_module] THEN
  MESON_TAC[MODULE_ISOMORPHISM_COMPOSE]);;

(* TRANS_TAC for a relation on pairs: given th of the form                   *)
(* R (x,y) /\ R (y,z) ==> R (x,z) and a middle term tm, reduce R (l,r) to    *)
(* R (l,tm) /\ R (tm,r), instantiating the types of th to those of l, tm, r. *)
let (PAIR_TRANS_TAC:thm->term->tactic) =
  fun th ->
    let ctm = snd(strip_forall(concl th)) in
    let cl,cr = dest_conj(lhand ctm) in
    let x,y = dest_pair(rand cl) and z = snd(dest_pair(rand cr)) in
    fun tm (asl,w as gl) ->
      let l,r = dest_pair(rand w) in
      let ilist =
        itlist2 type_match (map type_of [x;y;z]) (map type_of [l;tm;r]) [] in
      let th' = INST_TYPE ilist th in
      (MATCH_MP_TAC th' THEN EXISTS_TAC tm) gl;;

let ISOMORPHIC_MODULE_TRANS_TAC = PAIR_TRANS_TAC ISOMORPHIC_MODULE_TRANS;;

let MODULE_ISOMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ isomorphic_module r (M,N) ==> module r N`,
  REWRITE_TAC[isomorphic_module] THEN
  MESON_TAC[MODULE_EPIMORPHIC_IMAGE; MODULE_ISOMORPHISM_IMP_EPIMORPHISM]);;

let ISOMORPHIC_MODULE_EQ_STRUCTURE = prove
 (`!r (M1:B group#(A->B->B)) M2.
        FST M1 = FST M2 /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M1)
               ==> SND M1 a x = SND M2 a x)
        ==> isomorphic_module r (M1,M2)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism] THEN
  MAP_EVERY EXISTS_TAC [`\x:B. x`; `\x:B. x`] THEN
  ASM_SIMP_TAC[module_isomorphisms; module_homomorphism;
               GROUP_HOMOMORPHISM_ID]);;

let MODULE_ISOMORPHISM_IMP_ISOMORPHIC_GROUP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_isomorphism r (M,N) f ==> FST M isomorphic_group FST N`,
  MESON_TAC[MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM;
            GROUP_ISOMORPHISM_IMP_ISOMORPHIC]);;

let ISOMORPHIC_MODULE_IMP_ISOMORPHIC_GROUP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        isomorphic_module r (M,N) ==> FST M isomorphic_group FST N`,
  REWRITE_TAC[isomorphic_module] THEN
  MESON_TAC[MODULE_ISOMORPHISM_IMP_ISOMORPHIC_GROUP]);;

let ISOMORPHIC_MODULE_TRIVIALITY = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        isomorphic_module r (M,N)
        ==> (trivial_group(FST M) <=> trivial_group(FST N))`,
  REWRITE_TAC[isomorphic_module] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ISOMORPHIC_GROUP_TRIVIALITY THEN
  REWRITE_TAC[isomorphic_group] THEN
  ASM_MESON_TAC[MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM]);;

let ISOMORPHIC_MODULE_CARD_EQ = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        isomorphic_module r (M,N)
        ==> group_carrier(FST M) =_c group_carrier(FST N)`,
  REWRITE_TAC[isomorphic_module] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ISOMORPHIC_GROUP_CARD_EQ THEN REWRITE_TAC[isomorphic_group] THEN
  ASM_MESON_TAC[MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM]);;

let ISOMORPHIC_MODULE_FINITENESS = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        isomorphic_module r (M,N)
        ==> (FINITE(group_carrier(FST M)) <=> FINITE(group_carrier(FST N)))`,
  REWRITE_TAC[isomorphic_module] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ISOMORPHIC_GROUP_FINITENESS THEN
  REWRITE_TAC[isomorphic_group] THEN
  ASM_MESON_TAC[MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM]);;

let ISOMORPHIC_TRIVIAL_MODULES = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\
        trivial_group(FST M) /\ trivial_group(FST N)
        ==> isomorphic_module r (M,N)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[isomorphic_module] THEN
  EXISTS_TAC `\x:B. group_id(FST(N:C group#(A->C->C)))` THEN
  ASM_SIMP_TAC[GSYM MODULE_MONOMORPHISM_EPIMORPHISM] THEN
  REWRITE_TAC[module_monomorphism; module_epimorphism] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ZERO; GROUP_MONOMORPHISM_EPIMORPHISM;
               GROUP_ISOMORPHISM_TRIVIAL]);;

(* Transport of structure: a map f that is injective on the carrier of a     *)
(* module M is an isomorphism from M to a module on the image of the         *)
(* carrier.                                                                  *)
let ISOMORPHIC_TRANSPORT_OF_MODULE = prove
 (`!(f:B->C) r (M:B group#(A->B->B)).
        module r M /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M) /\
               f x = f y ==> x = y)
        ==> ?N. module_isomorphism r (M,N) f`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[INJECTIVE_ON_LEFT_INVERSE; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `g:C->B` THEN DISCH_TAC THEN
  ABBREV_TAC
   `s = IMAGE (f:B->C) (group_carrier(FST(M:B group#(A->B->B))))` THEN
  MP_TAC(ISPECL
   [`f:B->C`; `g:C->B`; `FST(M:B group#(A->B->B))`; `s:C->bool`;
    `(f:B->C) (group_id(FST(M:B group#(A->B->B))))`;
    `\x. (f:B->C) (group_inv (FST(M:B group#(A->B->B))) ((g:C->B) x))`;
    `\x y. (f:B->C) (group_mul (FST(M:B group#(A->B->B))) ((g:C->B) x)
                                                         (g y))`]
   CREATE_ISOMORPHIC_COPY_OF_GROUP) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE; GROUP_ID];
    ALL_TAC] THEN
  ABBREV_TAC
   `H = group(s:C->bool,
              (f:B->C) (group_id(FST(M:B group#(A->B->B)))),
              (\x. f (group_inv (FST M) ((g:C->B) x))),
              (\x y. f (group_mul (FST M) (g x) (g y))))` THEN
  STRIP_TAC THEN
  EXISTS_TAC `(H:C group,
               \a y. (f:B->C) (SND(M:B group#(A->B->B)) a ((g:C->B) y)))` THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM] THEN
  REWRITE_TAC[module_homomorphism; FST; SND] THEN
  ASM_SMT_TAC[GROUP_ISOMORPHISMS_IMP_ISOMORPHISM;
                GROUP_ISOMORPHISM_IMP_HOMOMORPHISM]);;

let ISOMORPHIC_COPY_OF_MODULE = prove
 (`!r (M:B group#(A->B->B)) (s:C->bool).
        module r M
        ==> ((?N. group_carrier(FST N) = s /\ isomorphic_module r (M,N)) <=>
             group_carrier(FST M) =_c s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[isomorphic_module] THEN
    MESON_TAC[ISOMORPHIC_GROUP_CARD_EQ; isomorphic_group;
              MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM];
    REWRITE_TAC[EQ_C_BIJECTIONS; LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`f:B->C`; `g:C->B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:B->C`; `r:A ring`; `M:B group#(A->B->B)`]
    ISOMORPHIC_TRANSPORT_OF_MODULE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:C group#(A->C->C)` THEN
  DISCH_TAC THEN REWRITE_TAC[isomorphic_module] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o
    MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The automorphism group of a module: a subgroup of the symmetric group on  *)
(* the carrier (so that its elements are the identity outside the carrier),  *)
(* with I, inverse and composition as its operations, on the pattern of      *)
(* galois_group in Library/galois.ml.                                        *)
(* ------------------------------------------------------------------------- *)

let module_automorphism_group = new_definition
 `module_automorphism_group (r:A ring) (M:B group#(A->B->B)) =
        subgroup_generated (symmetric_group (group_carrier(FST M)))
                           {f | module_isomorphism r (M,M) f}`;;

let MODULE_AUTOMORPHISM_GROUP_PAIR = prove
 (`!r G (e:A->B->B).
        module_automorphism_group r (G,e) =
        subgroup_generated (symmetric_group (group_carrier G))
                           {f | module_isomorphism r ((G,e),(G,e)) f}`,
  REWRITE_TAC[module_automorphism_group]);;

let MODULE_AUTOMORPHISM_GROUP = prove
 (`(!r (M:B group#(A->B->B)).
        group_carrier(module_automorphism_group r M) =
        {f | f permutes group_carrier(FST M) /\
             module_isomorphism r (M,M) f}) /\
   (!r (M:B group#(A->B->B)). group_id(module_automorphism_group r M) = I) /\
   (!r (M:B group#(A->B->B)).
        group_inv(module_automorphism_group r M) = inverse) /\
   (!r (M:B group#(A->B->B)). group_mul(module_automorphism_group r M) = (o))`,
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[module_automorphism_group; SUBGROUP_GENERATED;
                SYMMETRIC_GROUP]] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[module_automorphism_group] THEN
  ONCE_REWRITE_TAC[SUBGROUP_GENERATED_RESTRICT] THEN
  REWRITE_TAC[SYMMETRIC_GROUP; INTER; IN_ELIM_THM] THEN
  MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
  REWRITE_TAC[subgroup_of; SYMMETRIC_GROUP; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[PERMUTES_I; MODULE_ISOMORPHISM_I] THEN CONJ_TAC THENL
   [X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
    ASM_SIMP_TAC[PERMUTES_INVERSE] THEN
    REWRITE_TAC[module_isomorphism] THEN EXISTS_TAC `f:B->B` THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `g:B->B` MP_TAC o
      GEN_REWRITE_RULE I [module_isomorphism]) THEN
    ASM_REWRITE_TAC[module_isomorphisms] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!y. y IN group_carrier(FST(M:B group#(A->B->B)))
          ==> inverse (f:B->B) y = g y`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> rand(concl th) = `g:B->B`)) THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [module_homomorphism])) THEN
    REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN EXISTS_TAC `g:B->B` THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `inverse (f:B->B) (f(SND (M:B group#(A->B->B)) a (g(x:B))))` THEN
      CONJ_TAC THENL [AP_TERM_TAC THEN ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]]];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `g:B->B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[PERMUTES_COMPOSE] THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Kernels and images of homomorphisms, and the first isomorphism theorem.   *)
(* The kernel and the image of a homomorphism f out of a module M are those  *)
(* of the homomorphism of the groups, group_kernel and group_image. They are *)
(* submodules, and M modulo the kernel is isomorphic to the image.           *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_GROUP_KERNEL = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module r (G,e) /\ module_homomorphism r ((G,e),(G',e')) f
        ==> submodule r (G,e) (group_kernel (G,G') f)`,
  REWRITE_TAC[module_homomorphism] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[submodule; SUBGROUP_GROUP_KERNEL] THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
  CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    ASM_SIMP_TAC[th] THEN MP_TAC(SPECL [`a:A`; `group_id G:B`] th)) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID th; GROUP_ID]) THEN
  ASM_MESON_TAC[GROUP_HOMOMORPHISM_OF_ID]);;

let SUBMODULE_GROUP_KERNEL_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module_homomorphism r (M,N) f
        ==> submodule r M (group_kernel (FST M,FST N) f)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MESON_TAC[SUBMODULE_GROUP_KERNEL]);;

let SUBMODULE_GROUP_IMAGE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module r (G,e) /\ module_homomorphism r ((G,e),(G',e')) f
        ==> submodule r (G',e') (group_image (G,G') f)`,
  REWRITE_TAC[module_homomorphism] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[submodule; SUBGROUP_GROUP_IMAGE] THEN
  REWRITE_TAC[group_image; IMP_CONJ; RIGHT_FORALL_IMP_THM;
              FORALL_IN_IMAGE] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(e:A->B->B) a x` THEN
  MODULE_ASM_SIMP_TAC[]);;

let SUBMODULE_GROUP_IMAGE_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module_homomorphism r (M,N) f
        ==> submodule r N (group_image (FST M,FST N) f)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MESON_TAC[SUBMODULE_GROUP_IMAGE]);;

let SUBMODULE_EQUALIZER = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g.
        module r M /\
        module_homomorphism r (M,N) f /\ module_homomorphism r (M,N) g
        ==> submodule r M {x | x IN group_carrier(FST M) /\ f x = g x}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->C`; `g:B->C`] THEN
  REWRITE_TAC[module_homomorphism; group_homomorphism; submodule;
              subgroup_of; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MATCH_MP MODULE_SMUL
    (ASSUME `module r (G:B group,e:A->B->B)`)]);;

let SUBMODULE_COMMON_KERNEL = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) s.
        module r M /\
        (!f. f IN s ==> module_homomorphism r (M,N) f)
        ==> submodule r M
             {x | x IN group_carrier(FST M) /\
                  !f. f IN s ==> f x = group_id(FST N)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(FST M) /\
         !f. f IN s ==> (f:B->C) x = group_id(FST N)} =
    INTERS (group_carrier(FST(M:B group#(A->B->B))) INSERT
            {group_kernel (FST M,FST(N:C group#(A->C->C))) f | f IN s})`
  SUBST1_TAC THENL
   [REWRITE_TAC[INTERS_INSERT; INTERS_GSPEC; group_kernel] THEN SET_TAC[];
    MATCH_MP_TAC SUBMODULE_INTERS THEN
    REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; FORALL_IN_GSPEC] THEN
    ASM_SIMP_TAC[SUBMODULE_GROUP_KERNEL_GEN; SUBMODULE_CARRIER_GEN]]);;

let FIRST_MODULE_ISOMORPHISM_THEOREM = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module r (G,e) /\ module_homomorphism r ((G,e),(G',e')) f
        ==> isomorphic_module r
             (quotient_module (G,e) (group_kernel (G,G') f),
              (subgroup_generated G' (group_image (G,G') f),e'))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `f:B->C`] SUBMODULE_GROUP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `group_kernel (G,G') (f:B->C)`] QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_PAIR]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FIRST_GROUP_ISOMORPHISM_THEOREM_EXPLICIT) THEN
  SUBGOAL_THEN
   `module (r:A ring) (quotient_module (G,e) (group_kernel (G,G') (f:B->C)))`
   (fun th -> REWRITE_TAC[isomorphic_module;
                          MATCH_MP MODULE_ISOMORPHISM_GROUP_ISOMORPHISM th])
  THENL [ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE]; ALL_TAC] THEN
  REWRITE_TAC[quotient_module; module_homomorphism] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:(B->bool)->C` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; NORMAL_SUBGROUP_GROUP_KERNEL] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  MODULE_ASM_SIMP_TAC[]);;

let FIRST_MODULE_EPIMORPHISM_THEOREM = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f.
        module r (G,e) /\ module_epimorphism r ((G,e),(G',e')) f
        ==> isomorphic_module r
             (quotient_module (G,e) (group_kernel (G,G') f),(G',e'))`,
  REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `f:B->C`] FIRST_MODULE_ISOMORPHISM_THEOREM) THEN
  ASM_REWRITE_TAC[group_image; SUBGROUP_GENERATED_GROUP_CARRIER]);;

(* The first isomorphism theorem with its isomorphism, which takes the coset *)
(* of x to f x; and the same for an epimorphism.                             *)
let FIRST_MODULE_ISOMORPHISM_THEOREM_EXPLICIT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module_homomorphism r (M,N) f
        ==> ?g. module_isomorphism r
                 (quotient_module M (group_kernel (FST M,FST N) f),
                  module_on N (group_image (FST M,FST N) f)) g /\
                !x. x IN group_carrier(FST M)
                    ==> g(right_coset (FST M)
                                      (group_kernel (FST M,FST N) f) x) =
                        f x`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; MODULE_ON_PAIR] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`;
    `f:B->C`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `f:B->C`] SUBMODULE_GROUP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `group_kernel (G,G') (f:B->C)`] QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_PAIR]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FIRST_GROUP_ISOMORPHISM_THEOREM_EXPLICIT) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:(B->bool)->C` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `module (r:A ring) (quotient_module (G,e) (group_kernel (G,G') (f:B->C)))`
   (fun th -> REWRITE_TAC[GSYM(MATCH_MP MODULE_MONOMORPHISM_EPIMORPHISM th)])
  THENL [ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE]; ALL_TAC] THEN
  REWRITE_TAC[module_monomorphism; module_epimorphism] THEN
  REWRITE_TAC[TAUT `(p /\ q) /\ (p /\ r) <=> p /\ q /\ r`] THEN
  REWRITE_TAC[quotient_module; module_homomorphism; FST; SND] THEN
  ASM_REWRITE_TAC[GROUP_MONOMORPHISM_EPIMORPHISM] THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; NORMAL_SUBGROUP_GROUP_KERNEL] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  MODULE_ASM_SIMP_TAC[]);;

let FIRST_MODULE_EPIMORPHISM_THEOREM_EXPLICIT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module_epimorphism r (M,N) f
        ==> ?g. module_isomorphism r
                 (quotient_module M (group_kernel (FST M,FST N) f),N) g /\
                !x. x IN group_carrier(FST M)
                    ==> g(right_coset (FST M)
                                      (group_kernel (FST M,FST N) f) x) =
                        f x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_epimorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `f:B->C`] FIRST_MODULE_ISOMORPHISM_THEOREM_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [GROUP_EPIMORPHISM]) THEN
  REWRITE_TAC[MODULE_ON_CARRIER]);;

let ISOMORPHIC_MODULE_EPIMORPHISM_QUOTIENT = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) f.
        module r M /\ module_epimorphism r (M,M') f
        ==> isomorphic_module r
             (M',quotient_module M (group_kernel (FST M,FST M') f))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
  ASM_SIMP_TAC[FIRST_MODULE_EPIMORPHISM_THEOREM]);;

let ISOMORPHIC_QUOTIENT_MODULE_TRIVIAL = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> isomorphic_module r (quotient_module M {group_id(FST M)},M)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                 `e:A->B->B`; `\x:B. x`] FIRST_MODULE_ISOMORPHISM_THEOREM) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID; group_image; IMAGE_ID;
                  SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  MATCH_MP_TAC(MESON[]
   `!r a b (a':X group#(A->X->X)) (b':Y group#(A->Y->Y)).
        a = a' /\ b = b'
        ==> isomorphic_module r (a,b) ==> isomorphic_module r (a',b')`) THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM; IN_SING] THEN
  MESON_TAC[GROUP_ID]);;

(* ------------------------------------------------------------------------- *)
(* Homomorphisms and submodules. A homomorphism restricts to the module on a *)
(* subset, and maps into the module on a set that contains its image; a      *)
(* monomorphism is an isomorphism onto its image. Images and preimages of    *)
(* submodules are submodules, the image of a span is the span of the image,  *)
(* and homomorphisms that agree on a set agree on its span. An ideal of r is *)
(* a module: the module on it in r as a module over itself.                  *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_FROM_SUBMODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) s f.
        module_homomorphism r (M,N) f
        ==> module_homomorphism r (module_on M s,N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; module_on; FST; SND; module_homomorphism] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

let MODULE_HOMOMORPHISM_INTO_SUBMODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) t f.
        module_homomorphism r (M,N) f /\
        IMAGE f (group_carrier(FST M)) SUBSET t
        ==> module_homomorphism r (M,module_on N t) f`,
  REWRITE_TAC[FORALL_PAIR_THM; module_on; FST; SND; module_homomorphism] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP]);;

let MODULE_HOMOMORPHISM_MONOMORPHISM_FACTOR = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
        module r N /\
        module_homomorphism r (M,P) f /\ module_monomorphism r (N,P) g /\
        IMAGE f (group_carrier(FST M)) SUBSET IMAGE g (group_carrier(FST N))
        ==> ?h. module_homomorphism r (M,N) h /\
                !x. x IN group_carrier(FST M) ==> g(h x) = f x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[module_monomorphism; group_monomorphism; module_homomorphism;
              GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `h = \y:B. @w:C. w IN group_carrier(FST(N:C group#(A->C->C))) /\
                    (g:C->D) w = (f:B->D) y` THEN
  SUBGOAL_THEN
   `!y w. w IN group_carrier(FST(N:C group#(A->C->C))) /\
          (g:C->D) w = (f:B->D) y
          ==> (h:B->C) y = w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "h" THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `z:C` THEN
    REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:B group#(A->B->B)))
        ==> (h:B->C) x IN group_carrier(FST(N:C group#(A->C->C))) /\
            (g:C->D) (h x) = (f:B->D) x`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `h:B->C` THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`] MODULE_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

let MODULE_ISOMORPHISM_ONTO_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M
        ==> (module_isomorphism r
              (M,module_on N (group_image (FST M,FST N) f)) f <=>
             module_monomorphism r (M,N) f)`,
  let lemma = prove
   (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
          module r M /\ module_monomorphism r (M,N) f
          ==> module_isomorphism r
               (M,module_on N (group_image (FST M,FST N) f)) f`,
    REWRITE_TAC[FORALL_PAIR_THM; module_monomorphism; FST; SND] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM; MODULE_ON;
                 GROUP_ISOMORPHISM_ONTO_IMAGE] THEN
    MP_TAC(ISPECL [`r:A ring`; `(p1:B group,p2:A->B->B)`;
                   `(p1':C group,p2':A->C->C)`;
                   `group_image (p1:B group,p1':C group) f`; `f:B->C`]
                  MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    ASM_REWRITE_TAC[FST; SND; group_image; SUBSET_REFL]) in
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM; MODULE_ON;
                 GROUP_ISOMORPHISM_ONTO_IMAGE] THEN
    REWRITE_TAC[module_monomorphism; module_homomorphism; MODULE_ON;
                group_monomorphism;
                GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[lemma]]);;

let MODULE_ISOMORPHISM_BETWEEN_SUBMODULES = prove
 (`!r G (e:A->B->B) H (f:A->C->C) h s t.
        module_isomorphism r ((G,e),(H,f)) h /\
        s SUBSET group_carrier G /\ IMAGE h s = t
        ==> module_isomorphism r
             ((subgroup_generated G s,e),(subgroup_generated H t,f)) h`,
  REWRITE_TAC[module_isomorphism; module_isomorphisms;
              module_homomorphism] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:C->B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:B group`; `H:C group`; `s:B->bool`; `t:C->bool`;
                 `h:B->C`; `k:C->B`]
    GROUP_ISOMORPHISMS_BETWEEN_SUBGROUPS) THEN
  ASM_REWRITE_TAC[group_isomorphisms; SUBSET_REFL] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

let MODULE_RING_IDEAL = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> module r (module_on (ring_module r) j) /\
            module_monomorphism r
             (module_on (ring_module r) j,ring_module r) (\x. x)`,
  SIMP_TAC[MODULE_MONOMORPHISM_INCLUSION; MODULE_MODULE_ON;
           MODULE_RING_MODULE; SUBMODULE_RING_MODULE]);;

let SUBMODULE_HOMOMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f s.
        module_homomorphism r (M,N) f /\ submodule r M s
        ==> submodule r N (IMAGE f s)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`] THEN
  REWRITE_TAC[module_homomorphism; submodule] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
              MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(e:A->B->B) a x` THEN
  ASM_SIMP_TAC[]);;

let SUBMODULE_HOMOMORPHIC_PREIMAGE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f t.
        module r (G,e) /\
        module_homomorphism r ((G,e),(G',e')) f /\ submodule r (G',e') t
        ==> submodule r (G,e) {x | x IN group_carrier G /\ f x IN t}`,
  REWRITE_TAC[module_homomorphism; submodule] THEN REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_HOMOMORPHIC_PREIMAGE]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN MODULE_ASM_SIMP_TAC[]);;

let MODULE_SPAN_HOMOMORPHIC_IMAGE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f s.
        module r (G,e) /\
        module_homomorphism r ((G,e),(G',e')) f /\ s SUBSET group_carrier G
        ==> IMAGE f (module_span r (G,e) s) =
            module_span r (G',e') (IMAGE f s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `IMAGE (f:B->C) s SUBSET group_carrier G'` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [module_span] THEN
    REWRITE_TAC[SUBSET_INTER; SUBSET_INTERS; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
                    MODULE_SPAN_SUBSET) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN ASM SET_TAC[];
      X_GEN_TAC `t:C->bool` THEN STRIP_TAC] THEN
    MATCH_MP_TAC(SET_RULE
     `s SUBSET {x | x IN group_carrier(G:B group) /\ (f:B->C) x IN t}
      ==> IMAGE f s SUBSET t`) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN
      MAP_EVERY EXISTS_TAC [`G':C group`; `e':A->C->C`] THEN
      ASM_REWRITE_TAC[];
      ASM SET_TAC[]];
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `(G:B group,e:A->B->B)` THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
                    MODULE_SPAN_SUPERSET) THEN
      ASM SET_TAC[]]]);;

let MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f s.
        module r M /\ module_homomorphism r (M,N) f /\
        s SUBSET group_carrier(FST M)
        ==> IMAGE f (module_span r M s) = module_span r N (IMAGE f s)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; MODULE_SPAN_HOMOMORPHIC_IMAGE]);;

let MODULE_HOMOMORPHISMS_EQ_ON_SPAN = prove
 (`!r G (e:A->B->B) P (g:A->C->C) h h' s.
        module r (G,e) /\
        module_homomorphism r ((G,e),(P,g)) h /\
        module_homomorphism r ((G,e),(P,g)) h' /\
        (!x. x IN s /\ x IN group_carrier G ==> h x = h' x)
        ==> !x. x IN module_span r (G,e) s ==> h x = h' x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_span r (G:B group,e:A->B->B) s SUBSET
    {x | x IN group_carrier G /\ (h:B->C) x = h' x}`
  MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
  CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                              SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  MODULE_ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL]);;

let MODULE_ISOMORPHISM_SUBMODULE_GENERATED_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) h s.
        module r M /\ module_isomorphism r (M,N) h /\
        s SUBSET group_carrier(FST M)
        ==> module_isomorphism r
             (submodule_generated r M s,
              submodule_generated r N (IMAGE h s)) h`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                       `e':A->C->C`; `h:B->C`; `s:B->bool`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[SUBMODULE_GENERATED_PAIR] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_BETWEEN_SUBMODULES THEN
  ASM_REWRITE_TAC[MODULE_SPAN_SUBSET] THEN
  MATCH_MP_TAC MODULE_SPAN_HOMOMORPHIC_IMAGE THEN
  ASM_MESON_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* Homomorphisms and quotient modules. A homomorphism that kills n factors   *)
(* through M/n, one that kills the kernel of an epimorphism factors through  *)
(* the epimorphism, and one that maps n into n' induces a map from M/n to    *)
(* N/n'. The span of the cosets of a set is the image of its span. The       *)
(* second and third isomorphism theorems are derived from the explicit forms *)
(* for groups, and an isomorphism of modules induces isomorphisms of their   *)
(* quotients and subquotients.                                               *)
(* ------------------------------------------------------------------------- *)

let QUOTIENT_MODULE_UNIVERSAL = prove
 (`!r G (e:A->B->B) n G' (e':A->C->C) f.
        module r (G,e) /\ submodule r (G,e) n /\
        module_homomorphism r ((G,e),(G',e')) f /\
        n SUBSET group_kernel (G,G') f
        ==> ?g. module_homomorphism r (quotient_module (G,e) n,(G',e')) g /\
                !x. x IN group_carrier G ==> g(right_coset G n x) = f x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_PAIR]) THEN
  MP_TAC(ISPECL [`G:B group`; `G':C group`; `n:B->bool`; `f:B->C`]
                QUOTIENT_GROUP_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `g:(B->bool)->C` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[quotient_module; module_homomorphism] THEN
  MODULE_ASM_SIMP_TAC[QUOTIENT_GROUP; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                      FORALL_IN_GSPEC]);;

let MODULE_HOMOMORPHISM_EPIMORPHISM_FACTOR = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
        module r M /\
        module_epimorphism r (M,N) f /\ module_homomorphism r (M,P) g /\
        group_kernel (FST M,FST N) f SUBSET group_kernel (FST M,FST P) g
        ==> ?h. module_homomorphism r (N,P) h /\
                !x. x IN group_carrier(FST M) ==> h(f x) = g x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[group_image] o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) = `f:B->C`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) = `g:B->D`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> rand(concl th) = `f:B->C`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> rand(concl th) = `g:B->D`)) THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier(FST(M:B group#(A->B->B))) /\
           y IN group_carrier(FST M)
           ==> group_mul (FST(N:C group#(A->C->C))) ((f:B->C) x) (f y) =
               f(group_mul (FST M) x y)) /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
           ==> SND N a ((f:B->C) x) = f(SND M a x)) /\
    (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
           ==> (g:B->D)(group_mul (FST M) x y) =
               group_mul (FST(P:D group#(A->D->D))) (g x) (g y)) /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
           ==> (g:B->D)(SND M a x) = SND P a (g x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `module_homomorphism r
      (M:B group#(A->B->B),N:C group#(A->C->C)) f` THEN
    UNDISCH_TAC `module_homomorphism r
      (M:B group#(A->B->B),P:D group#(A->D->D)) g` THEN
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(FST(M:B group#(A->B->B))) /\
          y IN group_carrier(FST M) /\ (f:B->C) x = f y
          ==> (g:B->D) x = g y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `group_kernel (FST(M:B group#(A->B->B)),FST(N:C group#(A->C->C))) f
      SUBSET group_kernel (FST M,FST(P:D group#(A->D->D))) g` THEN
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `group_div (FST(M:B group#(A->B->B))) x y`) THEN
    ASM_SIMP_TAC[GROUP_DIV; GROUP_DIV_REFL; GROUP_DIV_EQ_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:B group#(A->B->B)))
        ==> (g:B->D) (@x'. x' IN group_carrier(FST M) /\
                           (f:B->C) x' = f x) = g x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\z. (g:B->D) (@x. x IN group_carrier(FST(M:B group#(A->B->B))) /\
                      (f:B->C) x = z)` THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM] THEN
  UNDISCH_TAC
   `IMAGE (f:B->C) (group_carrier(FST(M:B group#(A->B->B)))) =
    group_carrier(FST(N:C group#(A->C->C)))` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ASM_SIMP_TAC[GROUP_MUL; MATCH_MP MODULE_SMUL_GEN
    (ASSUME `module r (M:B group#(A->B->B))`)]);;

(* The map of the quotients that f induces takes a coset X to the coset of   *)
(* f(@x. x IN X), which for the coset of x is the coset of f x.              *)
let MODULE_HOMOMORPHISM_QUOTIENT_MAP = prove
 (`!r G (e:A->B->B) n G' (e':A->C->C) n' f.
        module r (G,e) /\ submodule r (G,e) n /\
        module r (G',e') /\ submodule r (G',e') n' /\
        module_homomorphism r ((G,e),(G',e')) f /\
        (!x. x IN n ==> f x IN n')
        ==> module_homomorphism r
             (quotient_module (G,e) n,quotient_module (G',e') n')
             (\X. right_coset G' n' (f(@x. x IN X))) /\
            !x. x IN group_carrier G
                ==> right_coset G' n' (f(@y. y IN right_coset G n x)) =
                    right_coset G' n' (f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G':C group`; `e':A->C->C`; `n':C->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G':C group`; `e':A->C->C`; `n':C->bool`]
                SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
                MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G':C group`; `e':A->C->C`]
                MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(n:B->bool) normal_subgroup_of G /\ (n':C->bool) normal_subgroup_of G'`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE
   [module_homomorphism; group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
   check (fun th -> fst(strip_comb(concl th)) = `module_homomorphism:A ring->
     (B group#(A->B->B))#(C group#(A->C->C))->(B->C)->bool`)) THEN
  SUBGOAL_THEN
   `!x:B. x IN group_carrier G
          ==> right_coset G' n' ((f:B->C)(@y. y IN right_coset G n x)) =
              right_coset G' n' (f x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ABBREV_TAC `y = @y:B. y IN right_coset G n x` THEN
    SUBGOAL_THEN `(y:B) IN right_coset G n x` ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:B` THEN
      ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[RIGHT_COSET; SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G y (group_inv G x) IN (n:B->bool)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; group_div] THEN
    SUBGOAL_THEN
     `group_mul G' ((f:B->C) y) (group_inv G' (f x)) =
      f(group_mul G y (group_inv G x))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[quotient_module; module_homomorphism; GROUP_HOMOMORPHISM;
              SUBSET; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC; GROUP_SETMUL_RIGHT_COSET;
               GROUP_MUL] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  EXISTS_TAC `(f:B->C) x` THEN ASM_SIMP_TAC[]);;

let MODULE_SPAN_QUOTIENT_MODULE = prove
 (`!r G (e:A->B->B) n s.
        module r (G,e) /\ submodule r (G,e) n /\ s SUBSET group_carrier G
        ==> module_span r (quotient_module (G,e) n)
                        (IMAGE (right_coset G n) s) =
            IMAGE (right_coset G n) (module_span r (G,e) s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`]
                MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[quotient_module; module_epimorphism] THEN
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MODULE_SPAN_HOMOMORPHIC_IMAGE THEN ASM_REWRITE_TAC[]);;

let ISOMORPHIC_QUOTIENT_MODULE_ISOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) h t.
        module r M /\ module_isomorphism r (M,N) h /\ submodule r M t
        ==> isomorphic_module r
             (quotient_module M t,quotient_module N (IMAGE h t))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                       `e':A->C->C`; `h:B->C`; `t:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `module r (H:C group,e':A->C->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE; MODULE_ISOMORPHISM_IMP_EPIMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (H:C group,e':A->C->C) (IMAGE (h:B->C) t)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `(G:B group,e:A->B->B)` THEN
    ASM_MESON_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `quotient_module (H:C group,e':A->C->C) (IMAGE (h:B->C) t)`;
                 `right_coset (H:C group) (IMAGE (h:B->C) t) o h`]
    ISOMORPHIC_MODULE_EPIMORPHISM_QUOTIENT) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `H:C group`; `e':A->C->C`; `IMAGE (h:B->C) t`]
      MODULE_EPIMORPHISM_RIGHT_COSET) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_EPIMORPHISM) THEN
    REWRITE_TAC[quotient_module; module_epimorphism] THEN
    SMT_TAC[MODULE_HOMOMORPHISM_COMPOSE; GROUP_EPIMORPHISM_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel
     (G:B group,FST(quotient_module (H:C group,e':A->C->C) (IMAGE (h:B->C) t)))
     (right_coset H (IMAGE h t) o h) = t`
  SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier G /\ y IN group_carrier G /\ (h:B->C) x = h y
           ==> x = y) /\
    (!x. x IN group_carrier G ==> (h:B->C) x IN group_carrier H) /\
    (t:B->bool) SUBSET group_carrier G /\
    IMAGE (h:B->C) t subgroup_of H /\ abelian_group (H:C group)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM) THEN
    REWRITE_TAC[GROUP_ISOMORPHISM; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET];
      ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP];
      ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]];
    ALL_TAC] THEN
  REWRITE_TAC[group_kernel; quotient_module; FST; o_THM] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_ID; ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN group_carrier G` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP] THEN REWRITE_TAC[IN_IMAGE] THEN
    ASM SET_TAC[];
    ASM SET_TAC[]]);;

(* For an epimorphism f from M onto M' and a submodule s of M, the quotient  *)
(* of M by s + ker f is isomorphic to the quotient of M' by f(s).            *)
let ISOMORPHIC_QUOTIENT_MODULE_EPIMORPHIC_IMAGE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f s.
        module r (G,e) /\
        module_epimorphism r ((G,e),(G',e')) f /\ submodule r (G,e) s
        ==> isomorphic_module r
              (quotient_module (G,e)
                (group_setmul G s (group_kernel (G,G') f)),
               quotient_module (G',e') (IMAGE f s))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module r (G':C group,e':A->C->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_PAIR]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  SUBGOAL_THEN
   `submodule r (G':C group,(e':A->C->C)) (IMAGE (f:B->C) s) /\
    (IMAGE (f:B->C) s) normal_subgroup_of G' /\
    (IMAGE (f:B->C) s) subgroup_of G' /\ (s:B->bool) SUBSET group_carrier G /\
    abelian_group (G:B group)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `a /\ (a ==> b /\ c) /\ d /\ x ==> a /\ b /\ c /\ d /\ x`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `(G:B group,(e:A->B->B))` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      SUBGOAL_THEN `abelian_group (G':C group)` ASSUME_TAC THENL
       [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
      ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP];
      ASM_MESON_TAC[SUBMODULE_IMP_SUBSET];
      ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]];
    ALL_TAC] THEN
  ABBREV_TAC `fs = IMAGE (f:B->C) s` THEN
  ABBREV_TAC `Qf = quotient_module (G':C group,(e':A->C->C)) fs` THEN
  SUBGOAL_THEN
   `module r (Qf:(C->bool)group#(A->(C->bool)->(C->bool))) /\
    group_id(FST Qf) = fs /\
    module_epimorphism r ((G':C group,(e':A->C->C)),Qf) (right_coset G' fs)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Qf" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[quotient_module; FST] THEN ASM_SIMP_TAC[QUOTIENT_GROUP_ID];
      MATCH_MP_TAC MODULE_EPIMORPHISM_RIGHT_COSET THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_epimorphism r ((G:B group,(e:A->B->B)),
      (Qf:(C->bool)group#(A->(C->bool)->(C->bool)))) (right_coset G' fs o f)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE; FST] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(G':C group,(e':A->C->C))` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `module_epimorphism r ((G':C group,(e':A->C->C)),
          (Qf:(C->bool)group#(A->(C->bool)->(C->bool)))) (right_coset G' fs)`
      THEN SIMP_TAC[MODULE_EPIMORPHISM_SURJECTIVE];
      REWRITE_TAC[IMAGE_o] THEN
      REWRITE_TAC[ASSUME
       `IMAGE (f:B->C) (group_carrier G) = group_carrier G'`] THEN
      UNDISCH_TAC
       `module_epimorphism r ((G':C group,(e':A->C->C)),
          (Qf:(C->bool)group#(A->(C->bool)->(C->bool)))) (right_coset G' fs)`
      THEN SIMP_TAC[MODULE_EPIMORPHISM_SURJECTIVE; FST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (G,FST(Qf:(C->bool)group#(A->(C->bool)->(C->bool))))
      (right_coset G' fs o (f:B->C)) =
    group_setmul G s (group_kernel (G,G') f)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_kernel; o_THM] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN
    REWRITE_TAC[IN_ELIM_THM; group_setmul] THEN
    ASM_CASES_TAC `(x:B) IN group_carrier G` THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B`
        STRIP_ASSUME_TAC)) THEN
      UNDISCH_TAC `~((x:B) IN group_carrier G)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_MUL THEN ASM SET_TAC[]] THEN
    SUBGOAL_THEN `(f:B->C) x IN group_carrier G'` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G':C group`; `fs:C->bool`; `(f:B->C) x`]
      RIGHT_COSET_EQ_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBST1_TAC(SYM(ASSUME `IMAGE (f:B->C) s = fs`)) THEN
    REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`y:B`; `group_mul G (group_inv G y) (x:B)`] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                   GROUP_MUL_LID] THEN
      MP_TAC(ISPECL [`G:B group`; `G':C group`; `f:B->C`]
        GROUP_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`G:B group`; `G':C group`; `f:B->C`]
        GROUP_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_INV] THEN
      MATCH_MP_TAC GROUP_MUL_LINV THEN ASM SET_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B`
        STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:B group`; `G':C group`; `f:B->C`]
        GROUP_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
        W(MP_TAC o PART_MATCH (lhand o rand) (SPEC_ALL th) o lhand o snd)) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL_RID THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`;
    `FST(Qf:(C->bool)group#(A->(C->bool)->(C->bool)))`;
    `SND(Qf:(C->bool)group#(A->(C->bool)->(C->bool)))`;
    `right_coset (G':C group) fs o (f:B->C)`]
    FIRST_MODULE_ISOMORPHISM_THEOREM) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `module_epimorphism r
        ((G:B group,(e:A->B->B)),(Qf:(C->bool)group#(A->(C->bool)->(C->bool))))
        (right_coset G' fs o (f:B->C))` THEN
    SIMP_TAC[MODULE_EPIMORPHISM_SURJECTIVE];
    ALL_TAC] THEN
  MP_TAC(ASSUME
   `module_epimorphism r
      ((G:B group,(e:A->B->B)),(Qf:(C->bool)group#(A->(C->bool)->(C->bool))))
      (right_coset G' fs o (f:B->C))`) THEN
  REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE; FST] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[group_image; SUBGROUP_GENERATED_GROUP_CARRIER; PAIR]);;

let SECOND_MODULE_ISOMORPHISM_THEOREM = prove
 (`!r G (e:A->B->B) s t.
        module r (G,e) /\ submodule r (G,e) s /\ submodule r (G,e) t
        ==> isomorphic_module r
             (quotient_module (subgroup_generated G s,e) (s INTER t),
              quotient_module
               (subgroup_generated G (group_setmul G s t),e) t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `(s:B->bool) subgroup_of G /\ (t:B->bool) normal_subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `s:B->bool`; `t:B->bool`]
                SECOND_GROUP_ISOMORPHISM_THEOREM_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(B->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `st = group_setmul G s (t:B->bool)` THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) st` ASSUME_TAC THENL
   [EXPAND_TAC "st" THEN MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:B->bool) SUBSET st /\ t SUBSET st /\ st subgroup_of G /\
    (s INTER t) normal_subgroup_of subgroup_generated G s`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "st" THEN
    ASM_SMT_TAC[GROUP_SETMUL_INC; SUBMODULE_IMP_SUBGROUP;
                  NORMAL_SUBGROUP_INTER_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (subgroup_generated G s,(e:A->B->B)) /\
    module r (subgroup_generated G st,e)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[MODULE_SUBMODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (subgroup_generated G s,(e:A->B->B)) (s INTER t) /\
    submodule r (subgroup_generated G st,e) t`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_OF_SUBGROUP_GENERATED; SUBMODULE_INTER;
                 INTER_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (s:B->bool)`;
                 `e:A->B->B`; `s INTER (t:B->bool)`] QUOTIENT_MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (st:B->bool)`;
                 `e:A->B->B`; `t:B->bool`] QUOTIENT_MODULE_SMUL) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               RIGHT_COSET_SUBGROUP_GENERATED;
               GROUP_SETMUL_SUBGROUP_GENERATED] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[isomorphic_module] THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM;
               MODULE_QUOTIENT_MODULE] THEN
  REWRITE_TAC[quotient_module; module_homomorphism] THEN
  EXISTS_TAC `f:(B->bool)->(B->bool)` THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               RIGHT_COSET_SUBGROUP_GENERATED;
               GROUP_SETMUL_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(e:A->B->B) a x IN s /\ (x:B) IN st` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[submodule]) THEN ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let THIRD_MODULE_ISOMORPHISM_THEOREM = prove
 (`!r G (e:A->B->B) m n.
        module r (G,e) /\ submodule r (G,e) n /\ submodule r (G,e) m /\
        n SUBSET m
        ==> isomorphic_module r
             (quotient_module (quotient_module (G,e) n)
                              (IMAGE (right_coset G n) m),
              quotient_module (G,e) m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `(n:B->bool) normal_subgroup_of G /\ (m:B->bool) normal_subgroup_of G /\
    IMAGE (right_coset G n) m normal_subgroup_of quotient_group G n`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; SUBMODULE_IMP_SUBGROUP;
                  NORMAL_SUBGROUP_QUOTIENT_GROUP_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `m:B->bool`; `n:B->bool`]
                THIRD_GROUP_ISOMORPHISM_THEOREM_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:((B->bool)->bool)->(B->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`]
                MODULE_QUOTIENT_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[quotient_module] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `submodule r (quotient_group G n,
                 (\a c. group_setmul G n (IMAGE ((e:A->B->B) a) c)))
              (IMAGE (right_coset G n) m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `(G:B group,e:A->B->B)` THEN
    ASM_SMT_TAC[module_epimorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_group G (n:B->bool)`;
                 `\a c. group_setmul G n (IMAGE ((e:A->B->B) a) c)`;
                 `IMAGE (right_coset G n) (m:B->bool)`]
                QUOTIENT_MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `m:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_module (G:B group,(e:A->B->B)) n`;
                 `IMAGE (right_coset G n) (m:B->bool)`]
                MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[quotient_module] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[isomorphic_module;
                MATCH_MP MODULE_ISOMORPHISM_GROUP_ISOMORPHISM th]) THEN
  REWRITE_TAC[module_homomorphism] THEN
  EXISTS_TAC `f:((B->bool)->bool)->(B->bool)` THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM; QUOTIENT_GROUP] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(e:A->B->B) a x IN group_carrier G` ASSUME_TAC THENL
   [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset G n (x:B) IN group_carrier(quotient_group G n)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* An isomorphism fi from X to Y induces an isomorphism from the subquotient *)
(* k1/s1 of X to the subquotient k2/s2 of Y, where k2 and s2 are the images  *)
(* of k1 and s1.                                                             *)
let MODULE_ISOMORPHISM_SUBQUOTIENTS = prove
 (`!r (X:C group#(A->C->C)) (Y:B group#(A->B->B)) fi k1 s1 k2 s2.
        module r X /\ module_isomorphism r (X,Y) fi /\
        submodule r X k1 /\ s1 SUBSET k1 /\ submodule r Y s2 /\
        IMAGE fi k1 = k2 /\ IMAGE fi s1 = s2
        ==> ?f. module_isomorphism r
                 (quotient_module (module_on X k1) s1,
                  quotient_module (module_on Y k2) s2) f`,
  (REWRITE_TAC[FORALL_PAIR_THM; MODULE_ON_PAIR; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:C group`; `e:A->C->C`; `H:B group`;
                       `e':A->B->B`; `fi:C->B`; `k1:C->bool`; `s1:C->bool`;
                       `k2:B->bool`; `s2:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `submodule r (H:B group,e':A->B->B) k2 /\ (s2:B->bool) SUBSET k2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    ASM_MESON_TAC[SUBMODULE_HOMOMORPHIC_IMAGE;
                  MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `module r (H:B group,e':A->B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE; MODULE_ISOMORPHISM_IMP_EPIMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `module r (subgroup_generated G k1,(e:A->C->C)) /\
                module r (subgroup_generated H k2,(e':A->B->B))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (subgroup_generated H k2,(e':A->B->B)) s2`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_OF_SUBGROUP_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated (G:C group) k1) = k1 /\
                group_carrier(subgroup_generated (H:B group) k2) = k2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[submodule; CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  ABBREV_TAC `ps = \x. right_coset (subgroup_generated (H:B group) k2) s2
                         ((fi:C->B) x)` THEN
  SUBGOAL_THEN
   `module_homomorphism r ((subgroup_generated G k1,(e:A->C->C)),
                           quotient_module
                             (subgroup_generated H k2,(e':A->B->B)) s2)
                        (ps:C->B->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ps" THEN
    SUBGOAL_THEN
      `(\x. right_coset (subgroup_generated (H:B group) k2) s2 ((fi:C->B) x)) =
                  right_coset (subgroup_generated H k2) s2 o fi`
                    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(subgroup_generated (H:B group) k2,(e':A->B->B))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
      [`r:A ring`;
       `(subgroup_generated (G:C group) k1,(e:A->C->C))`;
       `(H:B group,(e':A->B->B))`;
       `k2:B->bool`;
       `fi:C->B`]
        MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      REWRITE_TAC[module_on; FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `(G:C group,(e:A->C->C))`;
                       `(H:B group,(e':A->B->B))`; `k1:C->bool`; `fi:C->B`]
          MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
        REWRITE_TAC[module_on; FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_MESON_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
        ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
      FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_EPIMORPHISM_RIGHT_COSET o
        CONJ (ASSUME `module r (subgroup_generated H k2,(e':A->B->B))`)) THEN
      REWRITE_TAC[MODULE_EPIMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC]) THEN
  (REWRITE_TAC[GSYM isomorphic_module] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subgroup_generated (G:C group) k1`;
    `e:A->C->C`;
    `FST(quotient_module (subgroup_generated (H:B group) k2,(e':A->B->B)) s2)`;
    `SND(quotient_module (subgroup_generated (H:B group) k2,(e':A->B->B)) s2)`;
    `ps:C->B->bool`] FIRST_MODULE_ISOMORPHISM_THEOREM) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `abelian_group(subgroup_generated (H:B group) k2)`
     ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(s2:B->bool) normal_subgroup_of subgroup_generated H k2`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
    ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[quotient_module] THEN
  SUBGOAL_THEN
   `group_kernel (subgroup_generated (G:C group) k1,
                  quotient_group (subgroup_generated (H:B group) k2) s2) ps
                  = s1`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_kernel; QUOTIENT_GROUP_ID] THEN EXPAND_TAC "ps" THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:C` THEN
    ASM_CASES_TAC `(x:C) IN k1` THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC; ASM SET_TAC[]] THEN
    SUBGOAL_THEN `(fi:C->B) x IN group_carrier(subgroup_generated H k2)`
      ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (H:B group) k2`;
      `s2:B->bool`;
      `(fi:C->B) x`]
      RIGHT_COSET_EQ_SUBGROUP) THEN
    ANTS_TAC THENL
    [ASM_SMT_TAC[normal_subgroup_of]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o
                  check (fun th -> try
                           fst(dest_const(fst(strip_comb(concl th)))) =
                           "module_isomorphism" with _ -> false)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM) THEN
    REWRITE_TAC[group_isomorphism; group_isomorphisms] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o
                  check (fun th -> concl th = `IMAGE (fi:C->B) s1 = s2`)) THEN
    REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `x:C = y` (fun th -> ASM_REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[SUBSET; submodule; SUBGROUP_OF_IMP_SUBSET];
      DISCH_TAC THEN EXISTS_TAC `x:C` THEN ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `group_image (subgroup_generated (G:C group) k1,
                 quotient_group (subgroup_generated (H:B group) k2) s2) ps =
    group_carrier(quotient_group (subgroup_generated H k2) s2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_image; QUOTIENT_GROUP] THEN EXPAND_TAC "ps" THEN
    UNDISCH_TAC `IMAGE (fi:C->B) k1 = k2` THEN SET_TAC[];
    REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER]]));;

(* ------------------------------------------------------------------------- *)
(* The product of two modules. prod_module M N is a module exactly when M    *)
(* and N are. Its projections and injections, the map (x,y) |-> h1 x + h2 y  *)
(* out of it and the paired maps into it are homomorphisms. The product with *)
(* a trivial module is isomorphic to the other factor. If submodules s and t *)
(* meet in {0} and s + t = M, then M is isomorphic to the product of the     *)
(* modules on s and t.                                                       *)
(* ------------------------------------------------------------------------- *)

let prod_module = new_definition
 `prod_module (M:B group#(A->B->B)) (N:C group#(A->C->C)) =
        prod_group (FST M) (FST N),(\a (x,y). SND M a x,SND N a y)`;;

let PROD_MODULE_PAIR = prove
 (`!G (e:A->B->B) H (f:A->C->C).
        prod_module (G,e) (H,f) =
        prod_group G H,(\a (x,y). e a x,f a y)`,
  REWRITE_TAC[prod_module]);;

let MODULE_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r (prod_module M N) <=> module r M /\ module r N`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
  REWRITE_TAC[prod_module; module_def; ABELIAN_PROD_GROUP; PROD_GROUP;
              FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
  EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `G:B group` GROUP_ID) THEN
  MP_TAC(ISPEC `H:C group` GROUP_ID) THEN
  REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_MESON_TAC[]);;

let PROD_MODULE = prove
 (`(!(M:B group#(A->B->B)) (N:C group#(A->C->C)).
        group_carrier(FST(prod_module M N)) =
        group_carrier(FST M) CROSS group_carrier(FST N)) /\
   (!(M:B group#(A->B->B)) (N:C group#(A->C->C)).
        group_id(FST(prod_module M N)) =
        (group_id(FST M),group_id(FST N))) /\
   (!(M:B group#(A->B->B)) (N:C group#(A->C->C)).
        group_inv(FST(prod_module M N)) =
        \(x,y). group_inv (FST M) x,group_inv (FST N) y) /\
   (!(M:B group#(A->B->B)) (N:C group#(A->C->C)).
        group_mul(FST(prod_module M N)) =
        \(x,y) (x',y'). group_mul (FST M) x x',group_mul (FST N) y y') /\
   (!(M:B group#(A->B->B)) (N:C group#(A->C->C)).
        SND(prod_module M N) = \a (x,y). SND M a x,SND N a y)`,
  REWRITE_TAC[prod_module; PROD_GROUP]);;

let MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module_homomorphism r (prod_module M N,M) FST /\
        module_homomorphism r (prod_module M N,N) SND`,
  REWRITE_TAC[FORALL_PAIR_THM; prod_module; module_homomorphism;
              GROUP_HOMOMORPHISM; PROD_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_CROSS] THEN
  SIMP_TAC[FORALL_PAIR_THM]);;

let MODULE_HOMOMORPHISM_PROD_MODULE_INJECTIONS = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        module r (G,e) /\ module r (H,f)
        ==> module_homomorphism r ((G,e),prod_module (G,e) (H,f))
                                  (\x. x,group_id H) /\
            module_homomorphism r ((H,f),prod_module (G,e) (H,f))
                                  (\y. group_id G,y)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[prod_module; module_homomorphism; GROUP_HOMOMORPHISM;
              PROD_GROUP; SUBSET; FORALL_IN_IMAGE; IN_CROSS] THEN
  MODULE_ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID]);;

let MODULE_HOMOMORPHISM_PROD_MODULE_SUM = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) h1 h2.
        module r (P,g) /\
        module_homomorphism r ((G,e),(P,g)) h1 /\
        module_homomorphism r ((H,f),(P,g)) h2
        ==> module_homomorphism r (prod_module (G,e) (H,f),(P,g))
                                  (\z. group_mul P (h1(FST z)) (h2(SND z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `!a b c d. a IN group_carrier P /\ b IN group_carrier P /\
              c IN group_carrier P /\ d IN group_carrier P
              ==> group_mul P (group_mul P a b) (group_mul P c d) =
                  group_mul P (group_mul P a c) (group_mul P (b:D) d)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL] THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[abelian_group];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; GROUP_HOMOMORPHISM;
                              SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[prod_module; module_homomorphism; GROUP_HOMOMORPHISM;
              PROD_GROUP; SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
              IN_CROSS; FST; SND] THEN
  MODULE_ASM_SIMP_TAC[GROUP_MUL]);;

let MODULE_HOMOMORPHISM_PAIRED = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) h k.
        module_homomorphism r (M,prod_module N P) (\x. h x,k x) <=>
        module_homomorphism r (M,N) h /\ module_homomorphism r (M,P) k`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[module_homomorphism; prod_module; GROUP_HOMOMORPHISM_PAIRED] THEN
  REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]);;

let MODULE_ISOMORPHISM_PROD_MODULE_PAIRED = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C))
     (N1:D group#(A->D->D)) (N2:E group#(A->E->E)) f1 f2.
        module_isomorphism r (M1,N1) f1 /\ module_isomorphism r (M2,N2) f2
        ==> module_isomorphism r (prod_module M1 M2,prod_module N1 N2)
             (\(x,y). f1 x,f2 y)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `G2:C group`; `e2:A->C->C`;
    `H1:D group`; `d1:A->D->D`; `H2:E group`; `d2:A->E->E`;
    `f1:B->D`; `f2:C->E`] THEN
  REWRITE_TAC[module_isomorphism; module_isomorphisms; module_homomorphism;
              prod_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `g1:D->B` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `g2:E->C` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\(x:D,y:E). (g1:D->B) x,(g2:E->C) y` THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_PAIRED2] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; PAIR_EQ] THEN
  ASM_SIMP_TAC[]);;

let ISOMORPHIC_MODULE_PROD_MODULES = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C))
     (N1:D group#(A->D->D)) (N2:E group#(A->E->E)).
        isomorphic_module r (M1,N1) /\ isomorphic_module r (M2,N2)
        ==> isomorphic_module r (prod_module M1 M2,prod_module N1 N2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[isomorphic_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `f1:B->D`)
                             (X_CHOOSE_TAC `f2:C->E`)) THEN
  EXISTS_TAC `\(x:B,y:C). (f1:B->D) x,(f2:C->E) y` THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_PROD_MODULE_PAIRED]);;

let ISOMORPHIC_MODULE_PROD_MODULE_SYM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        isomorphic_module r (prod_module M N,prod_module N M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism; module_isomorphisms;
              module_homomorphism; prod_module] THEN
  MAP_EVERY EXISTS_TAC [`\(x:B,y:C). y,x`; `\(y:C,x:B). x,y`] THEN
  MP_TAC(ISPECL [`G:B group`; `H:C group`]
    GROUP_ISOMORPHISMS_PROD_GROUP_SWAP) THEN
  REWRITE_TAC[group_isomorphisms] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_PAIR_THM]);;

let ISOMORPHIC_PROD_TRIVIAL_MODULE = prove
 (`(!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ trivial_group(FST M)
        ==> isomorphic_module r (prod_module M N,N)) /\
   (!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r N /\ trivial_group(FST N)
        ==> isomorphic_module r (prod_module M N,M)) /\
   (!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ trivial_group(FST M)
        ==> isomorphic_module r (N,prod_module M N)) /\
   (!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r N /\ trivial_group(FST N)
        ==> isomorphic_module r (M,prod_module M N))`,
  let lemma = prove
   (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
          module r M /\ trivial_group(FST M)
          ==> isomorphic_module r (prod_module M N,N)`,
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
    STRIP_TAC THEN
    REWRITE_TAC[isomorphic_module; module_isomorphism; module_isomorphisms;
                module_homomorphism; prod_module] THEN
    MAP_EVERY EXISTS_TAC [`SND:B#C->C`; `\y:C. group_id G:B,y`] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM_SND; GROUP_HOMOMORPHISM_PAIRED;
                GROUP_HOMOMORPHISM_TRIVIAL; GROUP_HOMOMORPHISM_ID] THEN
    REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; PAIR_EQ] THEN
    FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP MODULE_SMUL_ID th]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[trivial_group]) THEN ASM SET_TAC[]) in
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ALL_TAC;
    ISOMORPHIC_MODULE_TRANS_TAC
     `prod_module (N:C group#(A->C->C)) (M:B group#(A->B->B))` THEN
    REWRITE_TAC[ISOMORPHIC_MODULE_PROD_MODULE_SYM];
    ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM];
    ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
    ISOMORPHIC_MODULE_TRANS_TAC
     `prod_module (N:C group#(A->C->C)) (M:B group#(A->B->B))` THEN
    REWRITE_TAC[ISOMORPHIC_MODULE_PROD_MODULE_SYM]] THEN
  MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[]);;

let MODULE_ISOMORPHISM_INTERNAL_DIRECT_SUM = prove
 (`!r G (e:A->B->B) s t.
        module r (G,e) /\ submodule r (G,e) s /\ submodule r (G,e) t /\
        s INTER t = {group_id G} /\ group_setmul G s t = group_carrier G
        ==> module_isomorphism r
             (prod_module (subgroup_generated G s,e)
                          (subgroup_generated G t,e),(G,e))
             (\(x,y). group_mul G x y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `(s:B->bool) subgroup_of G /\ (t:B->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM; MODULE_PROD_MODULE;
               MODULE_SUBMODULE] THEN
  REWRITE_TAC[prod_module; module_homomorphism] THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_GROUP_MUL; GROUP_HOMOMORPHISM_GROUP_MUL;
               SUBSET_REFL] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `x:B`; `y:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN group_carrier G /\ (y:B) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; MODULE_ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The product of a family of modules. An indexed family of modules is a     *)
(* function M:K->B group#(A->B->B); product_module k M has the product group *)
(* of the groups of the M i for i in k, with the scalars acting on each      *)
(* component, and it is a module exactly when the M i are. Homomorphisms     *)
(* into the factors combine into a homomorphism into the product, and        *)
(* homomorphisms, epimorphisms and isomorphisms between the factors into one *)
(* between the products.                                                     *)
(* ------------------------------------------------------------------------- *)

let product_module = new_definition
 `product_module k (M:K->B group#(A->B->B)) =
        product_group k (\i. FST(M i)),
        (\a x. RESTRICTION k (\i. SND(M i) a (x i)))`;;

let PRODUCT_MODULE = prove
 (`(!k (M:K->B group#(A->B->B)).
        group_carrier(FST(product_module k M)) =
        cartesian_product k (\i. group_carrier(FST(M i)))) /\
   (!k (M:K->B group#(A->B->B)).
        group_id(FST(product_module k M)) =
        RESTRICTION k (\i. group_id(FST(M i)))) /\
   (!k (M:K->B group#(A->B->B)).
        group_inv(FST(product_module k M)) =
        \x. RESTRICTION k (\i. group_inv (FST(M i)) (x i))) /\
   (!k (M:K->B group#(A->B->B)).
        group_mul(FST(product_module k M)) =
        \x y. RESTRICTION k (\i. group_mul (FST(M i)) (x i) (y i))) /\
   (!k (M:K->B group#(A->B->B)).
        SND(product_module k M) =
        \a x. RESTRICTION k (\i. SND(M i) a (x i)))`,
  REWRITE_TAC[product_module; PRODUCT_GROUP]);;

let FST_PRODUCT_MODULE = prove
 (`!k (M:K->B group#(A->B->B)).
        FST(product_module k M) = product_group k (\i. FST(M i))`,
  REWRITE_TAC[product_module]);;

let PRODUCT_MODULE_EQ = prove
 (`!k (M:K->B group#(A->B->B)) M'.
        (!i. i IN k ==> M' i = M i)
        ==> product_module k M' = product_module k M`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[product_module; PAIR_EQ] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_GROUP_EQ THEN ASM_SIMP_TAC[];
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

let MODULE_HOMOMORPHISM_PRODUCT_PROJECTION = prove
 (`!r k (M:K->B group#(A->B->B)) i.
        i IN k ==> module_homomorphism r (product_module k M,M i) (\x. x i)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`; `i:K`] THEN
  DISCH_TAC THEN REWRITE_TAC[product_module; module_homomorphism; ETA_AX] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_PRODUCT_PROJECTION; RESTRICTION]);;

let MODULE_EPIMORPHISM_PRODUCT_PROJECTION = prove
 (`!r k (M:K->B group#(A->B->B)) i.
        i IN k ==> module_epimorphism r (product_module k M,M i) (\x. x i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_epimorphism] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PRODUCT_PROJECTION] THEN
  MP_TAC(ISPECL [`\i. FST((M:K->B group#(A->B->B)) i)`; `k:K->bool`; `i:K`]
    GROUP_EPIMORPHISM_PRODUCT_PROJECTION) THEN
  ASM_REWRITE_TAC[FST_PRODUCT_MODULE]);;

let MODULE_PRODUCT_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        module r (product_module k M) <=> !i. i IN k ==> module r (M i)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `product_module k (M:K->B group#(A->B->B))`;
      `(M:K->B group#(A->B->B)) i`; `\x:K->B. x i`]
     MODULE_EPIMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[MODULE_EPIMORPHISM_PRODUCT_PROJECTION];
    SPEC_TAC(`M:K->B group#(A->B->B)`,`M:K->B group#(A->B->B)`)] THEN
  REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN
  REWRITE_TAC[product_module; module_def; ABELIAN_PRODUCT_GROUP;
              PRODUCT_GROUP; FST; SND] THEN
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION;
              IN_CARTESIAN_PRODUCT; RESTRICTION_UNIQUE] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]);;

let MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:K->C group#(A->C->C)) (f:K->B->C) k.
        (!i. i IN k ==> module_homomorphism r (M,N i) (f i))
        ==> module_homomorphism r (M,product_module k N)
              (\x. RESTRICTION k (\i. f i x))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`; `H:K->C group`;
                       `e':K->A->C->C`; `f:K->B->C`; `k:K->bool`] THEN
  SIMP_TAC[product_module; module_homomorphism; ETA_AX] THEN STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
              RESTRICTION_IN_EXTENSIONAL] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(f:K->B->C) i` THEN ASM_SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[RESTRICTION]]);;

(* The kernel of a map into a product: the elements that every component     *)
(* takes to zero.                                                            *)
let GROUP_KERNEL_INTO_PRODUCT_MODULE = prove
 (`!(H:B group#(A->B->B)) (W:I->bool) (Z:I->C group#(A->C->C)) f.
        group_kernel (FST H,FST(product_module W Z))
                     (\x. RESTRICTION W (\v. f v x)) =
        {x | x IN group_carrier(FST H) /\
             !v. v IN W ==> f v x = group_id(FST(Z v))}`,
  REWRITE_TAC[group_kernel; product_module; PRODUCT_GROUP; FST; EXTENSION;
              IN_ELIM_THM; RESTRICTION_EXTENSION]);;

let MODULE_HOMOMORPHISM_PRODUCT_MODULE_MAP = prove
 (`!r k (M:K->B group#(A->B->B)) (N:K->C group#(A->C->C)) (f:K->B->C).
        (!i. i IN k ==> module_homomorphism r (M i,N i) (f i))
        ==> module_homomorphism r (product_module k M,product_module k N)
              (\x. RESTRICTION k (\i. f i (x i)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `product_module k (M:K->B group#(A->B->B))`;
                 `N:K->C group#(A->C->C)`;
                 `\i x. (f:K->B->C) i ((x:K->B) i)`; `k:K->bool`]
    MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\x:K->B. (f:K->B->C) i (x i)) = f i o (\x. x i)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `(M:K->B group#(A->B->B)) i` THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PRODUCT_PROJECTION]);;

let MODULE_EPIMORPHISM_PRODUCT_MODULE_MAP = prove
 (`!r k (M:K->B group#(A->B->B)) (N:K->C group#(A->C->C)) (f:K->B->C).
        (!i. i IN k ==> module_epimorphism r (M i,N i) (f i))
        ==> module_epimorphism r (product_module k M,product_module k N)
              (\x. RESTRICTION k (\i. f i (x i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_epimorphism; group_epimorphism] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE
   [TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM]) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `M:K->B group#(A->B->B)`;
                 `N:K->C group#(A->C->C)`; `f:K->B->C`]
        MODULE_HOMOMORPHISM_PRODUCT_MODULE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i IN k /\ x IN group_carrier(FST((M:K->B group#(A->B->B)) i))
          ==> (f:K->B->C) i x IN
              group_carrier(FST((N:K->C group#(A->C->C)) i))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "module_homomorphism"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; cartesian_product; IN_ELIM_THM] THEN
    SIMP_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; cartesian_product; IN_ELIM_THM] THEN
  X_GEN_TAC `y:K->C` THEN STRIP_TAC THEN
  EXISTS_TAC
   `RESTRICTION k (\i. @x. x IN group_carrier(FST((M:K->B group#(A->B->B)) i))
       /\
                           (f:K->B->C) i x = (y:K->C) i)` THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> ?x. x IN group_carrier(FST((M:K->B group#(A->B->B)) i)) /\
                (f:K->B->C) i x = (y:K->C) i`
  MP_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "IMAGE"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `(y:K->C) i`) THEN ASM_SIMP_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o GEN `i:K` o DISCH `(i:K) IN k` o SELECT_RULE o
    UNDISCH o SPEC `i:K`) THEN
  DISCH_TAC THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `i:K` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `EXTENSIONAL k (y:K->C)` THEN
  REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; IN] THEN ASM_MESON_TAC[IN]);;

let MODULE_ISOMORPHISM_PRODUCT_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)) (N:K->C group#(A->C->C)) (f:K->B->C).
        (!i. i IN k ==> module_isomorphism r (M i,N i) (f i))
        ==> module_isomorphism r (product_module k M,product_module k N)
             (\z. RESTRICTION k (\i. f i (z i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?g. !i. i IN k
            ==> module_isomorphism r ((N:K->C group#(A->C->C)) i,
                                      (M:K->B group#(A->B->B)) i) (g i) /\
                (!x. x IN group_carrier(FST(M i))
                     ==> g i ((f:K->B->C) i x) = x) /\
                (!y. y IN group_carrier(FST(N i)) ==> f i (g i y) = y)`
  (X_CHOOSE_TAC `g:K->C->B`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `product_module k (M:K->B group#(A->B->B))`;
                 `product_module k (N:K->C group#(A->C->C))`;
                 `\z. RESTRICTION k (\i. (f:K->B->C) i (z i))`;
                 `\z. RESTRICTION k (\i. (g:K->C->B) i (z i))`]
    MODULE_ISOMORPHISMS_IMP_ISOMORPHISM) THEN
  REWRITE_TAC[module_isomorphisms] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_PRODUCT_MODULE_MAP THEN
    ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_PRODUCT_MODULE_MAP THEN
    ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
    X_GEN_TAC `z:K->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC
     [`k:K->bool`;
      `\i:K. group_carrier(FST((M:K->B group#(A->B->B)) i))`] THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
    ASM_SIMP_TAC[RESTRICTION];
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST] THEN
    X_GEN_TAC `z:K->C` THEN DISCH_TAC THEN
    MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC
     [`k:K->bool`;
      `\i:K. group_carrier(FST((N:K->C group#(A->C->C)) i))`] THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
    ASM_SIMP_TAC[RESTRICTION]]);;

(* A set s of families in the M i that holds the zero family and is closed   *)
(* under the pointwise sums and scalar multiples gives a submodule of the    *)
(* product: the restrictions to k of its members.                            *)
let SUBMODULE_PRODUCT_MODULE_RESTRICTIONS = prove
 (`!r k (M:K->B group#(A->B->B)) s.
        (!i. i IN k ==> module r (M i)) /\
        (!f i. f IN s /\ i IN k ==> f i IN group_carrier(FST(M i))) /\
        (\i. group_id(FST(M i))) IN s /\
        (!f g. f IN s /\ g IN s
               ==> (\i. group_mul (FST(M i)) (f i) (g i)) IN s) /\
        (!a f. a IN ring_carrier r /\ f IN s ==> (\i. SND(M i) a (f i)) IN s)
        ==> submodule r (product_module k M) {RESTRICTION k f | f IN s}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[submodule; product_module; FST; SND; subgroup_of;
              PRODUCT_GROUP] THEN
  REWRITE_TAC[SUBSET; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `\i:K. group_id(FST((M:K->B group#(A->B->B)) i))` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
    EXISTS_TAC
     `\i:K. SND((M:K->B group#(A->B->B)) i) (ring_neg r (ring_1 r)) (f i)` THEN
    ASM_SIMP_TAC[RING_NEG; RING_1] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `i:K` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `module r (FST((M:K->B group#(A->B->B)) i),SND(M i))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[PAIR]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_NEG_SMUL th; MATCH_MP MODULE_1_SMUL th;
                   RING_1]);
    X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
    X_GEN_TAC `g:K->B` THEN DISCH_TAC THEN
    EXISTS_TAC
     `\i:K. group_mul (FST((M:K->B group#(A->B->B)) i)) (f i) (g i)` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
    EXISTS_TAC `\i:K. SND((M:K->B group#(A->B->B)) i) a (f i)` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION]]);;

let MODULE_ON_PRODUCT_MODULE = prove
 (`!k (M:K->B group#(A->B->B)) s.
        (!i. i IN k ==> (s i) subgroup_of FST(M i))
        ==> module_on (product_module k M) (cartesian_product k s) =
            product_module k (\i. module_on (M i) (s i))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_on; product_module; FST; SND; PAIR_EQ] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`k:K->bool`; `\i. FST((M:K->B group#(A->B->B)) i)`; `s:K->B->bool`]
   PRODUCT_GROUP_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[]);;

(* The product of the quotients M i / n i is the quotient of the product by  *)
(* the product of the n i: the isomorphism takes a family of cosets to its   *)
(* cartesian product, which is a coset of the product. So a product of       *)
(* subquotients is a subquotient of the product.                             *)
let MODULE_ISOMORPHISM_PRODUCT_QUOTIENT_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)) n.
        (!i. i IN k ==> module r (M i) /\ submodule r (M i) (n i))
        ==> module_isomorphism r
             (product_module k (\i. quotient_module (M i) (n i)),
              quotient_module (product_module k M) (cartesian_product k n))
             (cartesian_product k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module r (product_module k
      (\i. quotient_module ((M:K->B group#(A->B->B)) i) (n i))) /\
    module r (product_module k M)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REWRITE_TAC[MODULE_PRODUCT_MODULE] THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> (n i) subgroup_of FST((M:K->B group#(A->B->B)) i) /\
            (n i) normal_subgroup_of FST(M i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[submodule] THEN
    MESON_TAC[MODULE_IMP_ABELIAN_GROUP_GEN; ABELIAN_GROUP_NORMAL_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (product_module k (M:K->B group#(A->B->B)))
                (cartesian_product k n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[submodule; product_module; FST; SND;
                CARTESIAN_PRODUCT_SUBGROUP_OF_PRODUCT_GROUP;
                RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[submodule]) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\i. FST((M:K->B group#(A->B->B)) i)`; `n:K->B->bool`; `k:K->bool`]
   GROUP_ISOMORPHISM_PRODUCT_QUOTIENT_GROUP) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM] THEN
  REWRITE_TAC[module_homomorphism; product_module; quotient_module;
              FST; SND] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[th; REWRITE_RULE[GROUP_ISOMORPHISM] th;
                MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM th]) THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `x:K->B->bool`] THEN
  REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_TAC `y:K->B` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]))) THEN
  SUBGOAL_THEN
   `cartesian_product k (x:K->B->bool) =
    right_coset (product_group k (\i. FST((M:K->B group#(A->B->B)) i)))
                (cartesian_product k n) (RESTRICTION k y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RIGHT_COSET_PRODUCT_GROUP; CARTESIAN_PRODUCT_EQ] THEN
    DISJ2_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `product_group k (\i. FST((M:K->B group#(A->B->B)) i))`;
    `\(a:A) (x:K->B).
        RESTRICTION k (\i. SND((M:K->B group#(A->B->B)) i) a (x i))`;
    `cartesian_product k (n:K->B->bool)`] QUOTIENT_MODULE_SMUL) THEN
  REWRITE_TAC[GSYM product_module] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:A`; `RESTRICTION k (y:K->B)`]) THEN
  ASM_REWRITE_TAC[FST_PRODUCT_MODULE; PRODUCT_GROUP;
                  RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RIGHT_COSET_PRODUCT_GROUP; CARTESIAN_PRODUCT_EQ] THEN
  DISJ2_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST((M:K->B group#(A->B->B)) i)`;
    `SND((M:K->B group#(A->B->B)) i)`; `(n:K->B->bool) i`]
   QUOTIENT_MODULE_SMUL) THEN
  ASM_SIMP_TAC[PAIR]);;

let ISOMORPHIC_PRODUCT_MODULE_SUBQUOTIENTS = prove
 (`!r k (M:K->B group#(A->B->B)) s t.
        (!i. i IN k
             ==> module r (M i) /\ submodule r (M i) (s i) /\
                 submodule r (M i) (t i) /\ t i SUBSET s i)
        ==> isomorphic_module r
             (quotient_module
               (module_on (product_module k M) (cartesian_product k s))
               (cartesian_product k t),
              product_module k
               (\i. quotient_module (module_on (M i) (s i)) (t i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN k ==> (s i) subgroup_of FST((M:K->B group#(A->B->B)) i)`
  ASSUME_TAC THENL [ASM_MESON_TAC[submodule]; ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_ON_PRODUCT_MODULE] THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_ISOMORPHIC THEN
  EXISTS_TAC
   `cartesian_product (k:K->bool):(K->(B->bool))->((K->B)->bool)` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:K->bool`;
    `\i. module_on ((M:K->B group#(A->B->B)) i) (s i)`; `t:K->B->bool`]
   MODULE_ISOMORPHISM_PRODUCT_QUOTIENT_MODULE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MODULE_MODULE_ON] THEN REWRITE_TAC[module_on] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST((M:K->B group#(A->B->B)) i)`;
    `SND((M:K->B group#(A->B->B)) i)`; `(s:K->B->bool) i`;
    `(t:K->B->bool) i`] SUBMODULE_OF_SUBGROUP_GENERATED) THEN
  ASM_SIMP_TAC[PAIR]);;

let ALGEBRA_MODULE_PRODUCT_RING = prove
 (`!r k (R:K->B ring) (h:K->A->B).
        algebra_module (r,product_ring k R) (\x. RESTRICTION k (\i. h i x)) =
        product_module k (\i. algebra_module (r,R i) (h i))`,
  REWRITE_TAC[algebra_module; product_module; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP; PRODUCT_RING; PRODUCT_GROUP;
                FST];
    REWRITE_TAC[FUN_EQ_THM; PRODUCT_RING; SND; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* The direct sum of a family of modules: the families in the product that   *)
(* have finite support, so that it is the product when the index set is      *)
(* finite. Homomorphisms out of the summands combine into a homomorphism out *)
(* of the direct sum, and two homomorphisms out of it are equal if they      *)
(* agree on the images of the injections. A module is the direct sum of a    *)
(* finite family of submodules in which every element has exactly one        *)
(* decomposition.                                                            *)
(* ------------------------------------------------------------------------- *)

let sum_module = new_definition
 `sum_module k (M:K->B group#(A->B->B)) =
        sum_group k (\i. FST(M i)),
        (\a x. RESTRICTION k (\i. SND(M i) a (x i)))`;;

let SUM_MODULE = prove
 (`(!k (M:K->B group#(A->B->B)).
        group_carrier(FST(sum_module k M)) =
        {x | x IN cartesian_product k (\i. group_carrier(FST(M i))) /\
             FINITE {i | i IN k /\ ~(x i = group_id(FST(M i)))}}) /\
   (!k (M:K->B group#(A->B->B)).
        group_id(FST(sum_module k M)) =
        RESTRICTION k (\i. group_id(FST(M i)))) /\
   (!k (M:K->B group#(A->B->B)).
        group_inv(FST(sum_module k M)) =
        \x. RESTRICTION k (\i. group_inv (FST(M i)) (x i))) /\
   (!k (M:K->B group#(A->B->B)).
        group_mul(FST(sum_module k M)) =
        \x y. RESTRICTION k (\i. group_mul (FST(M i)) (x i) (y i))) /\
   (!k (M:K->B group#(A->B->B)).
        SND(sum_module k M) =
        \a x. RESTRICTION k (\i. SND(M i) a (x i)))`,
  REWRITE_TAC[sum_module; SUM_GROUP_CLAUSES]);;

let SUM_MODULE_EQ_PRODUCT_MODULE = prove
 (`!k (M:K->B group#(A->B->B)).
        FINITE k ==> sum_module k M = product_module k M`,
  SIMP_TAC[sum_module; product_module; SUM_GROUP_EQ_PRODUCT_GROUP]);;

let MODULE_HOMOMORPHISM_SUM_PROJECTION = prove
 (`!r k (M:K->B group#(A->B->B)) i.
        i IN k ==> module_homomorphism r (sum_module k M,M i) (\x. x i)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`; `i:K`] THEN
  DISCH_TAC THEN REWRITE_TAC[sum_module; module_homomorphism; ETA_AX] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_SUM_PROJECTION; RESTRICTION]);;

let MODULE_EPIMORPHISM_SUM_PROJECTION = prove
 (`!r k (M:K->B group#(A->B->B)) i.
        i IN k ==> module_epimorphism r (sum_module k M,M i) (\x. x i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_epimorphism] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SUM_PROJECTION] THEN
  MP_TAC(ISPECL [`\i. FST((M:K->B group#(A->B->B)) i)`; `k:K->bool`; `i:K`]
    GROUP_EPIMORPHISM_SUM_PROJECTION) THEN
  ASM_REWRITE_TAC[sum_module; FST]);;

let MODULE_SUM_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        module r (sum_module k M) <=> !i. i IN k ==> module r (M i)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `sum_module k (M:K->B group#(A->B->B))`;
      `(M:K->B group#(A->B->B)) i`; `\x:K->B. x i`]
     MODULE_EPIMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[MODULE_EPIMORPHISM_SUM_PROJECTION];
    SPEC_TAC(`M:K->B group#(A->B->B)`,`M:K->B group#(A->B->B)`)] THEN
  REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN DISCH_TAC THEN
  REWRITE_TAC[sum_module; sum_group; ETA_AX] THEN
  MATCH_MP_TAC MODULE_SUBMODULE THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:K->bool`;
                   `\i. (G:K->B group) i,(e:K->A->B->B) i`]
                  MODULE_PRODUCT_MODULE) THEN
    ASM_REWRITE_TAC[product_module; ETA_AX];
    REWRITE_TAC[submodule; SUBGROUP_SUM_GROUP]] THEN
  REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT;
              IN_CARTESIAN_PRODUCT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `module r ((G:K->B group) i,(e:K->A->B->B) i)` ASSUME_TAC
    THENL [ASM_MESON_TAC[]; MODULE_ASM_SIMP_TAC[]];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `i:K` THEN
    ASM_CASES_TAC `(i:K) IN k` THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `module r ((G:K->B group) i,(e:K->A->B->B) i)` MP_TAC
    THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONTRAPOS_THM] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID th])]);;

let MODULE_HOMOMORPHISM_SUM_INJECTION = prove
 (`!r k (M:K->B group#(A->B->B)) i.
        (!j. j IN k ==> module r (M j))
        ==> module_homomorphism r (M i,sum_module k M)
              (\x. RESTRICTION k (\j. if j = i then x
                                      else group_id(FST(M j))))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`; `i:K`] THEN
  STRIP_TAC THEN REWRITE_TAC[sum_module; module_homomorphism; ETA_AX] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_SUM_INJECTION] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `module r ((G:K->B group) j,(e:K->A->B->B) j)` ASSUME_TAC
  THENL [ASM_MESON_TAC[]; MODULE_ASM_SIMP_TAC[]]);;

let MODULE_HOMOMORPHISM_GROUP_SUM = prove
 (`!r k (M:K->B group#(A->B->B)) (H:C group) (e':A->C->C) (f:K->B->C).
        module r (H,e') /\
        (!i. i IN k ==> module_homomorphism r (M i,(H,e')) (f i))
        ==> module_homomorphism r (sum_module k M,(H,e'))
              (\x. group_sum H k (\i. f i (x i)))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`; `H:C group`;
                       `e':A->C->C`; `f:K->B->C`] THEN
  REWRITE_TAC[module_homomorphism] THEN STRIP_TAC THEN
  REWRITE_TAC[sum_module; module_homomorphism; ETA_AX] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_GROUP_SUM THEN
    ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `x:K->B`] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum (H:C group) k (\i. (e':A->C->C) a ((f:K->B->C) i (x i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`H:C group`; `H:C group`; `(e':A->C->C) a`; `k:K->bool`;
                 `\i. (f:K->B->C) i (x i)`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC
   (REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
    ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `i:K` THEN
    ASM_CASES_TAC `(i:K) IN k` THEN ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[];
    ASM_SMT_TAC[]]);;

(* By induction on the support: an element of the sum is the injection of    *)
(* one of its components plus an element with a smaller support.             *)
let MODULE_HOMOMORPHISMS_EQ_FROM_SUM_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)) (N:C group#(A->C->C)) f g.
        module_homomorphism r (sum_module k M,N) f /\
        module_homomorphism r (sum_module k M,N) g /\
        (!i x. i IN k /\ x IN group_carrier(FST(M i))
               ==> f(RESTRICTION k
                      (\j. if j = i then x else group_id(FST(M j)))) =
                   g(RESTRICTION k
                      (\j. if j = i then x else group_id(FST(M j)))))
        ==> !x. x IN group_carrier(FST(sum_module k M)) ==> f x = g x`,
  let lemma = prove
   (`!k (G:K->A group) (H:B group) f g.
        group_homomorphism (sum_group k G,H) f /\
        group_homomorphism (sum_group k G,H) g /\
        (!i x. i IN k /\ x IN group_carrier(G i)
               ==> f(RESTRICTION k (\j. if j = i then x else group_id(G j))) =
                   g(RESTRICTION k (\j. if j = i then x else group_id(G j))))
        ==> !x. x IN group_carrier(sum_group k G) ==> f x = g x`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "inj"))) THEN
    SUBGOAL_THEN
     `!t. FINITE t
          ==> !x:K->A. x IN group_carrier(sum_group k G) /\
                       {i | i IN k /\ ~(x i = group_id(G i))} SUBSET t
                       ==> (f:(K->A)->B) x = g x`
    MP_TAC THENL
     [ALL_TAC;
      DISCH_TAC THEN X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `{i | i IN k /\ ~((x:K->A) i = group_id(G i))}`) THEN
      ANTS_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o
          GEN_REWRITE_RULE RAND_CONV [CONJUNCT1 SUM_GROUP_CLAUSES]) THEN
        SIMP_TAC[IN_ELIM_THM];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[SUBSET_REFL]]] THEN
    ASSUM_LIST(MAP_EVERY ASSUME_TAC o
      mapfilter (MATCH_MP GROUP_HOMOMORPHISM_MUL)) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [X_GEN_TAC `x:K->A` THEN REWRITE_TAC[SUBSET_EMPTY] THEN STRIP_TAC THEN
      SUBGOAL_THEN `x = group_id(sum_group k (G:K->A group))` SUBST1_TAC THENL
       [REWRITE_TAC[SUM_GROUP_CLAUSES; RESTRICTION_UNIQUE_ALT] THEN
        UNDISCH_TAC `(x:K->A) IN group_carrier(sum_group k G)` THEN
        REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
        ASM SET_TAC[];
        ASM_MESON_TAC[GROUP_HOMOMORPHISM_OF_ID]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`j:K`; `t:K->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    X_GEN_TAC `x:K->A` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(j:K) IN k` THENL
     [ALL_TAC; USE_THEN "ih" MATCH_MP_TAC THEN ASM SET_TAC[]] THEN
    FIRST_ASSUM(MP_TAC o
      GEN_REWRITE_RULE RAND_CONV [CONJUNCT1 SUM_GROUP_CLAUSES]) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?z y:K->A.
          z IN group_carrier(sum_group k G) /\
          y IN group_carrier(sum_group k G) /\
          {i | i IN k /\ ~(y i = group_id(G i))} SUBSET t /\
          x = group_mul (sum_group k G) z y /\
          (f:(K->A)->B) z = g z`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`RESTRICTION k (\i. if i = j then (x:K->A) j else group_id(G i))`;
        `RESTRICTION k (\i. if i = j then group_id(G j) else (x:K->A) i)`] THEN
      REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:K->bool`; `G:K->A group`; `j:K`]
          GROUP_HOMOMORPHISM_SUM_INJECTION) THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN(MP_TAC o SPEC `(x:K->A) j` o CONJUNCT1) THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                    REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
        CONJ_TAC THENL
         [X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
          COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_ID];
          MATCH_MP_TAC FINITE_SUBSET THEN
          EXISTS_TAC `{i | i IN k /\ ~((x:K->A) i = group_id(G i))}` THEN
          ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
          X_GEN_TAC `i:K` THEN ASM_CASES_TAC `(i:K) IN k` THEN
          ASM_REWRITE_TAC[RESTRICTION] THEN
          ASM_CASES_TAC `i:K = j` THEN ASM_REWRITE_TAC[]];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        X_GEN_TAC `i:K` THEN ASM_CASES_TAC `(i:K) IN k` THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN
        ASM_CASES_TAC `i:K = j` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
        REWRITE_TAC[SUM_GROUP_CLAUSES; RESTRICTION_UNIQUE_ALT] THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID];
        USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `x:K->A`)) THEN
    ASM_SIMP_TAC[]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[module_homomorphism; sum_module; FST] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K->bool`; `\i. FST((M:K->B group#(A->B->B)) i)`;
    `FST(N:C group#(A->C->C))`; `f:(K->B)->C`; `g:(K->B)->C`] lemma) THEN
  ASM_REWRITE_TAC[]);;

let MODULE_ISOMORPHISM_SUM_MODULE_INTERNAL = prove
 (`!r G (e:A->B->B) k (n:K->B->bool).
        module r (G,e) /\ FINITE k /\
        (!i. i IN k ==> submodule r (G,e) (n i)) /\
        (!x. x IN group_carrier G
             ==> ?y. (!i. i IN k ==> y i IN n i) /\ group_sum G k y = x) /\
        (!y. (!i. i IN k ==> y i IN n i) /\ group_sum G k y = group_id G
             ==> !i. i IN k ==> y i = group_id G)
        ==> module_isomorphism r
             (sum_module k (\i. subgroup_generated G (n i),e),(G,e))
             (\y. group_sum G k y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  SUBGOAL_THEN `!i. i IN k ==> (n:K->B->bool) i subgroup_of G`
  ASSUME_TAC THENL [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(sum_group k (\i:K. subgroup_generated G (n i))) =
    {y | EXTENSIONAL k y /\ !i. i IN k ==> y i IN (n:K->B->bool) i}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUM_GROUP_CLAUSES; IN_CARTESIAN_PRODUCT; EXTENSION;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; FINITE_RESTRICT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`;
                 `\i:K. subgroup_generated G ((n:K->B->bool) i),(e:A->B->B)`;
                 `G:B group`; `e:A->B->B`; `\i:K x:B. x`]
    MODULE_HOMOMORPHISM_GROUP_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_SUBMODULE; module_homomorphism;
                 GROUP_HOMOMORPHISM_INCLUSION];
    REWRITE_TAC[ETA_AX; sum_module; FST; SND] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (group_sum G k)
          (group_carrier(sum_group k
            (\i:K. subgroup_generated G ((n:K->B->bool) i)))) =
    group_carrier(G:B group)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:K->B` (SUBST1_TAC o CONJUNCT1)) THEN
      REWRITE_TAC[GROUP_SUM];
      DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (is_forall o concl) o
      check (free_in `group_sum (G:B group) (k:K->bool)` o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:K->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION k (y:K->B)` THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`;
                 `\i:K. subgroup_generated G ((n:K->B->bool) i),(e:A->B->B)`]
    MODULE_SUM_MODULE) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE] THEN
  REWRITE_TAC[ETA_AX; sum_module; FST; SND] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP MODULE_ISOMORPHISM_GROUP_ISOMORPHISM th]) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[GROUP_ISOMORPHISM]] THEN
  MP_TAC(ISPECL [`sum_group k (\i:K. subgroup_generated G ((n:K->B->bool) i))`;
                 `G:B group`; `group_sum (G:B group) (k:K->bool)`]
    GROUP_MONOMORPHISM_ALT) THEN
  REWRITE_TAC[group_monomorphism] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1(GEN_REWRITE_RULE I
    [MODULE_HOMOMORPHISM_PAIR] th)]) THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  REWRITE_TAC[SUM_GROUP_CLAUSES; SUBGROUP_GENERATED] THEN
  X_GEN_TAC `y:K->B` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[RESTRICTION_UNIQUE] THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let RESTRICT_SCALARS_SUM_MODULE = prove
 (`!(h:A->C) k (M:K->B group#(C->B->B)).
        restrict_scalars h (sum_module k M) =
        sum_module k (\i. restrict_scalars h (M i))`,
  REWRITE_TAC[restrict_scalars; sum_module; FST; SND]);;

(* ------------------------------------------------------------------------- *)
(* Products and direct sums under a change of the index set: along a         *)
(* bijection, and over a disjoint union, a singleton and an insertion.       *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHIC_PRODUCT_MODULE_BIJECTIONS = prove
 (`!r s (M:K->B group#(A->B->B)) t (N:L->C group#(A->C->C)) f g.
        (!x. x IN s ==> f x IN t /\ g(f x) = x) /\
        (!y. y IN t ==> g y IN s /\ f(g y) = y) /\
        (!i. i IN s ==> isomorphic_module r (M i,N(f i)))
        ==> isomorphic_module r (product_module s M,product_module t N)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN GEN_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`H:L->C group`; `d:L->A->C->C`; `f:K->L`; `g:L->K`] THEN
  REPLICATE_TAC 2 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[product_module; FST; SND; ETA_AX] THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`h:K->B->C`; `k:K->C->B`] THEN
  REWRITE_TAC[module_isomorphisms; module_homomorphism; FORALL_AND_THM;
              TAUT `p ==> q /\ r <=> (p ==> q) /\ (p ==> r)`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\(x:K->B). RESTRICTION t (\j:L. (h:K->B->C) (g j) (x (g j)))`;
    `\(y:L->C). RESTRICTION s (\i:K. (k:K->C->B) i (y (f i)))`] THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `(q /\ q') /\ p /\ p' /\ r ==> (p /\ q) /\ (p' /\ q') /\ r`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:A`; `x:K->B`] THEN STRIP_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `j:L` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(g:L->K) j IN s /\ (f:K->L)(g j) = j` STRIP_ASSUME_TAC
      THENL [ASM_SMT_TAC[]; ASM_SIMP_TAC[RESTRICTION]];
      MAP_EVERY X_GEN_TAC [`a:A`; `y:L->C`] THEN STRIP_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `i:K` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(f:K->L) i IN t` ASSUME_TAC
      THENL [ASM_MESON_TAC[]; ASM_SIMP_TAC[RESTRICTION]]];
    ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; PRODUCT_GROUP; FORALL_IN_GSPEC;
    IMP_CONJ; CARTESIAN_PRODUCT_AS_RESTRICTIONS] THEN
  ASM_SIMP_TAC[RESTRICTION] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_COMPONENTWISE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PRODUCT_GROUP] THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN SIMP_TAC[RESTRICTION] THEN
  CONJ_TAC THENL [X_GEN_TAC `j:L`; X_GEN_TAC `i:K`] THEN
  DISCH_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THENL
   [EXISTS_TAC `(G:K->B group) (g(j:L))`;
    EXISTS_TAC `(H:L->C group) (f(i:K))`] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_PRODUCT_PROJECTION] THEN
  ASM_MESON_TAC[]);;

let ISOMORPHIC_SUM_MODULE_BIJECTIONS = prove
 (`!r s (M:K->B group#(A->B->B)) t (N:L->C group#(A->C->C)) f g.
        (!x. x IN s ==> f x IN t /\ g(f x) = x) /\
        (!y. y IN t ==> g y IN s /\ f(g y) = y) /\
        (!i. i IN s ==> isomorphic_module r (M i,N(f i)))
        ==> isomorphic_module r (sum_module s M,sum_module t N)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN GEN_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`H:L->C group`; `d:L->A->C->C`; `f:K->L`; `g:L->K`] THEN
  REPLICATE_TAC 2 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[sum_module; FST; SND; ETA_AX] THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`h:K->B->C`; `k:K->C->B`] THEN
  REWRITE_TAC[module_isomorphisms; module_homomorphism; FORALL_AND_THM;
              TAUT `p ==> q /\ r <=> (p ==> q) /\ (p ==> r)`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\(x:K->B). RESTRICTION t (\j:L. (h:K->B->C) (g j) (x (g j)))`;
    `\(y:L->C). RESTRICTION s (\i:K. (k:K->C->B) i (y (f i)))`] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_isomorphisms
     (sum_group s (G:K->B group),sum_group t (H:L->C group))
     ((\x. RESTRICTION t (\j. (h:K->B->C) (g j) (x (g j)))),
      (\y. RESTRICTION s (\i. (k:K->C->B) i (y ((f:K->L) i)))))`
  MP_TAC THENL
   [REWRITE_TAC[SUM_GROUP_ALT] THEN
    MATCH_MP_TAC GROUP_ISOMORPHISMS_BETWEEN_SUBGROUPS_ALT THEN
    CONJ_TAC THENL
     [REWRITE_TAC[group_isomorphisms] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION; PRODUCT_GROUP; FORALL_IN_GSPEC;
        IMP_CONJ; CARTESIAN_PRODUCT_AS_RESTRICTIONS] THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM_COMPONENTWISE] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PRODUCT_GROUP] THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN SIMP_TAC[RESTRICTION] THEN
      CONJ_TAC THENL [X_GEN_TAC `j:L`; X_GEN_TAC `i:K`] THEN
      DISCH_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THENL
       [EXISTS_TAC `(G:K->B group) (g(j:L))`;
        EXISTS_TAC `(H:L->C group) (f(i:K))`] THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_PRODUCT_PROJECTION] THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      SIMP_TAC[GSYM NOT_IMP; RESTRICTION] THEN
      REWRITE_TAC[NOT_IMP; IN_INTER; PRODUCT_GROUP] THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
      CONJ_TAC THENL [X_GEN_TAC `x:K->B`; X_GEN_TAC `y:L->C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
      MATCH_MP_TAC(MESON[FINITE_IMAGE; FINITE_SUBSET]
       `!f:X->Y. t SUBSET IMAGE f s ==> FINITE s ==> FINITE t`)
      THENL [EXISTS_TAC `f:K->L`; EXISTS_TAC `g:L->K`] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN
      ASM SET_TAC[]];
    REWRITE_TAC[group_isomorphisms] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:A`; `x:K->B`] THEN STRIP_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `j:L` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(g:L->K) j IN s /\ (f:K->L)(g j) = j` STRIP_ASSUME_TAC
      THENL [ASM_MESON_TAC[]; ASM_SIMP_TAC[RESTRICTION]];
      MAP_EVERY X_GEN_TAC [`a:A`; `y:L->C`] THEN STRIP_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `i:K` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(f:K->L) i IN t` ASSUME_TAC
      THENL [ASM_MESON_TAC[]; ASM_SIMP_TAC[RESTRICTION]]]]);;

let ISOMORPHIC_SUM_MODULE_DISJOINT_UNION = prove
 (`!r k l (M:K->B group#(A->B->B)).
        DISJOINT k l
        ==> isomorphic_module r
             (sum_module (k UNION l) M,
              prod_module (sum_module k M) (sum_module l M))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN DISCH_TAC THEN
  REWRITE_TAC[sum_module; prod_module; FST; SND; ETA_AX] THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism; module_isomorphisms;
              module_homomorphism] THEN
  MAP_EVERY EXISTS_TAC
   [`\f:K->B. RESTRICTION k f,RESTRICTION l f`;
    `\(f:K->B,g:K->B) x. if x IN k then f x else g x`] THEN
  MP_TAC(ISPECL [`G:K->B group`; `k:K->bool`; `l:K->bool`]
    GROUP_ISOMORPHISMS_SUM_GROUP_DISJOINT_UNION) THEN
  ASM_REWRITE_TAC[group_isomorphisms] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION; IN_UNION] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_UNION] THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(x:K) IN k` THEN ASM_REWRITE_TAC[]);;

let ISOMORPHIC_SUM_MODULE_SING = prove
 (`!r i (M:K->B group#(A->B->B)). isomorphic_module r (sum_module {i} M,M i)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN
  MP_TAC(ISPECL [`r:A ring`; `{i:K}`;
                 `\i:K. (G:K->B group) i,(e:K->A->B->B) i`; `i:K`]
    MODULE_HOMOMORPHISM_SUM_PROJECTION) THEN
  REWRITE_TAC[IN_SING; sum_module; FST; SND; ETA_AX] THEN DISCH_TAC THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism; module_isomorphisms] THEN
  MAP_EVERY EXISTS_TAC
   [`\x:K->B. x i`;
    `\a:B. RESTRICTION {i:K} (\j. if j = i then a else group_id(G j))`] THEN
  ASM_REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM_SUM_INJECTION] THEN
  REWRITE_TAC[RESTRICTION_UNIQUE; RESTRICTION_EXTENSION; SUM_GROUP_CLAUSES;
              IN_ELIM_THM; cartesian_product; IN_SING] THEN
  SIMP_TAC[FORALL_UNWIND_THM2; RESTRICTION; IN_SING]);;

let ISOMORPHIC_SUM_MODULE_INSERT = prove
 (`!r i k (M:K->B group#(A->B->B)).
        ~(i IN k)
        ==> isomorphic_module r
             (sum_module (i INSERT k) M,prod_module (M i) (sum_module k M))`,
  REPEAT STRIP_TAC THEN
  SUBST1_TAC(SET_RULE `(i:K) INSERT k = {i} UNION k`) THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module (sum_module {i:K} (M:K->B group#(A->B->B)))
                (sum_module k M)` THEN
  ASM_SIMP_TAC[ISOMORPHIC_SUM_MODULE_DISJOINT_UNION; DISJOINT_SING] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULES THEN
  REWRITE_TAC[ISOMORPHIC_SUM_MODULE_SING; ISOMORPHIC_MODULE_REFL]);;

let ISOMORPHIC_PRODUCT_MODULE_DISJOINT_UNION = prove
 (`!r k l (M:K->B group#(A->B->B)).
        DISJOINT k l
        ==> isomorphic_module r
             (product_module (k UNION l) M,
              prod_module (product_module k M) (product_module l M))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN DISCH_TAC THEN
  REWRITE_TAC[product_module; prod_module; FST; SND; ETA_AX] THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism; module_isomorphisms;
              module_homomorphism] THEN
  MAP_EVERY EXISTS_TAC
   [`\f:K->B. RESTRICTION k f,RESTRICTION l f`;
    `\(f:K->B,g:K->B) x. if x IN k then f x else g x`] THEN
  MP_TAC(ISPECL [`G:K->B group`; `k:K->bool`; `l:K->bool`]
    GROUP_ISOMORPHISMS_PRODUCT_GROUP_DISJOINT_UNION) THEN
  ASM_REWRITE_TAC[group_isomorphisms] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION; IN_UNION] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_UNION] THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(x:K) IN k` THEN ASM_REWRITE_TAC[]);;

let ISOMORPHIC_PRODUCT_MODULE_SING = prove
 (`!r i (M:K->B group#(A->B->B)).
        isomorphic_module r (product_module {i} M,M i)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN
  MP_TAC(ISPECL [`r:A ring`; `{i:K}`;
                 `\i:K. (G:K->B group) i,(e:K->A->B->B) i`; `i:K`]
    MODULE_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
  REWRITE_TAC[IN_SING; product_module; FST; SND; ETA_AX] THEN DISCH_TAC THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism; module_isomorphisms] THEN
  MAP_EVERY EXISTS_TAC
   [`\x:K->B. x i`;
    `\a:B. RESTRICTION {i:K} (\j. if j = i then a else group_id(G j))`] THEN
  ASM_REWRITE_TAC[module_homomorphism;
                  GROUP_HOMOMORPHISM_PRODUCT_INJECTION] THEN
  REWRITE_TAC[RESTRICTION_UNIQUE; RESTRICTION_EXTENSION; PRODUCT_GROUP;
              IN_ELIM_THM; cartesian_product; IN_SING] THEN
  SIMP_TAC[FORALL_UNWIND_THM2; RESTRICTION; IN_SING]);;

let ISOMORPHIC_PRODUCT_MODULE_INSERT = prove
 (`!r k a (M:K->B group#(A->B->B)).
        ~(a IN k)
        ==> isomorphic_module r
             (product_module (a INSERT k) M,
              prod_module (M a) (product_module k M))`,
  REPEAT STRIP_TAC THEN
  SUBST1_TAC(SET_RULE `(a:K) INSERT k = {a} UNION k`) THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module (product_module {a:K} (M:K->B group#(A->B->B)))
                (product_module k M)` THEN
  ASM_SIMP_TAC[ISOMORPHIC_PRODUCT_MODULE_DISJOINT_UNION; DISJOINT_SING] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULES THEN
  REWRITE_TAC[ISOMORPHIC_PRODUCT_MODULE_SING; ISOMORPHIC_MODULE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Free modules. free_module r k is the direct sum of copies of r indexed by *)
(* k: its elements are the families of scalars with finite support. Up to    *)
(* isomorphism the free module on a finite set depends only on the number of *)
(* its elements, and free_module r {i | i < m + n} is isomorphic to the      *)
(* product of the free modules on {i | i < m} and {i | i < n}.               *)
(* ------------------------------------------------------------------------- *)

let free_module = new_definition
 `free_module (r:A ring) (k:K->bool) = sum_module k (\i. ring_module r)`;;

let FREE_MODULE_ALT = prove
 (`!(r:A ring) (k:K->bool).
        free_module r k =
        sum_group k (\i. ring_additive_group r),
        (\a x. RESTRICTION k (\i. ring_mul r a (x i)))`,
  REWRITE_TAC[free_module; sum_module; ring_module]);;

let MODULE_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool). module r (free_module r k)`,
  REWRITE_TAC[free_module; MODULE_SUM_MODULE; MODULE_RING_MODULE]);;

let FREE_MODULE = prove
 (`(!(r:A ring) (k:K->bool).
        group_carrier(FST(free_module r k)) =
        {x | x IN EXTENSIONAL k /\ (!i. i IN k ==> x i IN ring_carrier r) /\
             FINITE {i | i IN k /\ ~(x i = ring_0 r)}}) /\
   (!(r:A ring) (k:K->bool).
        group_id(FST(free_module r k)) = RESTRICTION k (\i. ring_0 r)) /\
   (!(r:A ring) (k:K->bool).
        group_inv(FST(free_module r k)) =
        \x. RESTRICTION k (\i. ring_neg r (x i))) /\
   (!(r:A ring) (k:K->bool).
        group_mul(FST(free_module r k)) =
        \x y. RESTRICTION k (\i. ring_add r (x i) (y i))) /\
   (!(r:A ring) (k:K->bool).
        SND(free_module r k) =
        \a x. RESTRICTION k (\i. ring_mul r a (x i)))`,
  REWRITE_TAC[FREE_MODULE_ALT; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP;
              IN_CARTESIAN_PRODUCT; CONJ_ASSOC] THEN
  REWRITE_TAC[IN]);;

let RESTRICTION_IN_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool) x.
        FINITE k /\ (!i. i IN k ==> x i IN ring_carrier r)
        ==> RESTRICTION k x IN group_carrier(FST(free_module r k))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT1 FREE_MODULE; IN_ELIM_THM] THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[RESTRICTION] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `k:K->bool` THEN
  ASM_REWRITE_TAC[] THEN SET_TAC[]);;

let FREE_MODULE_COORDINATE = prove
 (`!(r:A ring) (s:K->bool) x i.
        x IN group_carrier(FST(free_module r s)) /\ i IN s
        ==> x i IN ring_carrier r`,
  SIMP_TAC[CONJUNCT1 FREE_MODULE; IN_ELIM_THM]);;

let FREE_MODULE_INV_DIV = prove
 (`(!(r:A ring) (s:K->bool) x.
        group_inv (FST(free_module r s)) x =
        RESTRICTION s (\i. ring_neg r (x i))) /\
   (!(r:A ring) (s:K->bool) x y.
        group_div (FST(free_module r s)) x y =
        RESTRICTION s (\i. ring_sub r (x i) (y i)))`,
  REWRITE_TAC[group_div; FREE_MODULE; ring_sub;
              RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION]);;

let FREE_MODULE_GROUP_SUM_APPLY = prove
 (`!r (s:S->bool) k (w:K->S->A) y.
        FINITE k /\
        (!i. i IN k ==> w i IN group_carrier(FST(free_module r s))) /\
        y IN s
        ==> group_sum (FST(free_module r s)) k w y = ring_sum r k (\i. w i y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`FST(free_module (r:A ring) (s:S->bool))`;
                 `ring_additive_group (r:A ring)`; `\x:S->A. x y`; `k:K->bool`;
                 `w:K->S->A`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; ABELIAN_RING_ADDITIVE_GROUP] THEN CONJ_TAC
     THENL
     [MATCH_MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring)
       (s:S->bool))`;
        `SND(free_module (r:A ring) (s:S->bool))`] MODULE_IMP_ABELIAN_GROUP)
          THEN
      REWRITE_TAC[PAIR; MODULE_FREE_MODULE];
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                  RING_ADDITIVE_GROUP; CONJUNCT1 FREE_MODULE;
                  IN_ELIM_THM;
                  FREE_MODULE; RESTRICTION] THEN
      ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; o_DEF]]);;

let FINITE_GROUP_CARRIER_FREE_MODULE = prove
 (`!(r:A ring) (s:K->bool).
        FINITE(ring_carrier r) /\ FINITE s
        ==> FINITE(group_carrier(FST(free_module r s)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FREE_MODULE_ALT; SUM_GROUP_CLAUSES] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{f:K->A | (!i. i IN s ==> f i IN ring_carrier r) /\
                        (!i. ~(i IN s) ==> f i = ARB)}` THEN
  ASM_SIMP_TAC[FINITE_FUNSPACE] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
              RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[MESON[IN] `!s (f:K->A). EXTENSIONAL s f <=> f IN EXTENSIONAL s`;
              IN_EXTENSIONAL] THEN
  MESON_TAC[]);;

let CARD_FREE_MODULE = prove
 (`!(r:A ring) (s:K->bool).
        FINITE(ring_carrier r) /\ FINITE s
        ==> CARD(group_carrier(FST(free_module r s))) =
            CARD(ring_carrier r) EXP CARD s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(FST(free_module (r:A ring) (s:K->bool))) =
    {x | (!i. i IN s ==> x i IN ring_carrier r) /\
         (!i. ~(i IN s) ==> x i = ARB)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[CONJUNCT1 FREE_MODULE; EXTENSIONAL; EXTENSION;
                IN_ELIM_THM] THEN
    X_GEN_TAC `x:K->A` THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:K->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    MATCH_MP_TAC HAS_SIZE_CARD THEN MATCH_MP_TAC HAS_SIZE_FUNSPACE THEN
    ASM_REWRITE_TAC[HAS_SIZE]]);;

let TRIVIAL_GROUP_FREE_MODULE_EMPTY = prove
 (`!r:A ring. trivial_group(FST(free_module r ({}:K->bool)))`,
  REWRITE_TAC[FREE_MODULE_ALT; TRIVIAL_SUM_GROUP; NOT_IN_EMPTY]);;

let SUBMODULE_FREE_MODULE_SUPPORT = prove
 (`!(r:A ring) (k:K->bool) (t:K->bool).
        submodule r (free_module r k)
         {y | y IN group_carrier(FST(free_module r k)) /\
              !i. i IN k /\ ~(i IN t) ==> (y:K->A) i = ring_0 r}`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  ASSUME_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_FREE_MODULE) THEN
  SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GROUP_ID];
    REWRITE_TAC[FREE_MODULE] THEN SIMP_TAC[RESTRICTION];
    GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
    REWRITE_TAC[FREE_MODULE_ALT; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[RESTRICTION; RING_NEG_0];
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL];
      ASM_SIMP_TAC[FREE_MODULE; RESTRICTION; RING_ADD_LZERO;
                   RING_0]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MODULE_NORM_TAC[];
      ASM_SIMP_TAC[FREE_MODULE; RESTRICTION; RING_MUL_RZERO]]]);;

let SUBMODULE_FREE_MODULE_COORDINATES = prove
 (`!(r:A ring) (k:K->bool) j.
        ring_ideal r j
        ==> submodule r (free_module r k)
             {y | y IN group_carrier(FST(free_module r k)) /\
                  !i. i IN k ==> (y:K->A) i IN j}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  ASSUME_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_FREE_MODULE) THEN
  SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GROUP_ID];
    ASM_SIMP_TAC[FREE_MODULE; RESTRICTION; IN_RING_IDEAL_0];
    GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
    REWRITE_TAC[FREE_MODULE_ALT; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_RING_IDEAL_NEG];
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL];
      ASM_SIMP_TAC[FREE_MODULE; RESTRICTION; IN_RING_IDEAL_ADD]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MODULE_NORM_TAC[];
      ASM_SIMP_TAC[FREE_MODULE; RESTRICTION;
                   IN_RING_IDEAL_LMUL]]]);;

let ISOMORPHIC_FREE_MODULE_NUMSEG = prove
 (`!(r:A ring) (k:K->bool).
        FINITE k
        ==> isomorphic_module r (free_module r (1..CARD k),free_module r k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FINITE_INDEX_NUMSEG]) THEN
  ABBREV_TAC `n = CARD(k:K->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->K`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN
   `!i. i IN 1..n ==> (@j. j IN 1..n /\ (f:num->K) j = f i) = i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_THEN
   `!i j. i IN 1..n /\ j IN 1..n /\ (f:num->K) i = f j ==> i = j`
   (K ALL_TAC) THEN
  REWRITE_TAC[free_module] THEN
  MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_BIJECTIONS THEN
  MAP_EVERY EXISTS_TAC
   [`f:num->K`; `\x:K. @i. i IN 1..n /\ (f:num->K) i = x`] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; ring_module; ISOMORPHIC_MODULE_REFL] THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; FUN_IN_IMAGE]);;

let ISOMORPHIC_FREE_MODULE_CARD = prove
 (`!(r:A ring) (k:K->bool) (l:L->bool).
        FINITE k /\ FINITE l /\ CARD k = CARD l
        ==> isomorphic_module r (free_module r k,free_module r l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K->bool`; `l:L->bool`] CARD_EQ_BIJECTIONS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:K->L`; `g:L->K`] THEN STRIP_TAC THEN
  REWRITE_TAC[free_module] THEN
  MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_BIJECTIONS THEN
  MAP_EVERY EXISTS_TAC [`f:K->L`; `g:L->K`] THEN
  ASM_REWRITE_TAC[ISOMORPHIC_MODULE_REFL]);;

let ISOMORPHIC_FREE_MODULE_PROD_MODULE = prove
 (`!(r:A ring) m n.
        isomorphic_module r
         (free_module r {i:num | i < m + n},
          prod_module (free_module r {i:num | i < m})
                      (free_module r {i:num | i < n}))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{i:num | i < m + n} =
    {i:num | i < m} UNION IMAGE (\i. m + i) {i:num | i < n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:num` THEN ASM_CASES_TAC `(x:num) < m` THEN
    ASM_REWRITE_TAC[] THENL
     [ASM_ARITH_TAC;
      EQ_TAC THENL
       [DISCH_TAC THEN EXISTS_TAC `x - m:num` THEN ASM_ARITH_TAC;
        STRIP_TAC THEN ASM_ARITH_TAC]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `free_module (r:A ring)
       ({i:num | i < m} UNION IMAGE (\i. m + i) {i:num | i < n})`;
    `prod_module (free_module (r:A ring) {i:num | i < m})
                 (free_module r (IMAGE (\i. m + i) {i:num | i < n}))`]
   ISOMORPHIC_MODULE_TRANS) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[free_module] THEN
    MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_DISJOINT_UNION THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM;
                NOT_IN_EMPTY] THEN
    ARITH_TAC;
    MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULES THEN
    REWRITE_TAC[ISOMORPHIC_MODULE_REFL] THEN
    MATCH_MP_TAC ISOMORPHIC_FREE_MODULE_CARD THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The standard basis of a free module, and its universal property.          *)
(* free_module_basis r k i is the family that is 1 at i and 0 elsewhere.     *)
(* Every element x of free_module r k is the sum of the x i times the basis  *)
(* vectors, so that a map v from k into a module extends to exactly one      *)
(* homomorphism on free_module r k, x |-> sum of x i times v i. Hence        *)
(* homomorphisms out of a free module lift along epimorphisms, and every     *)
(* module is an epimorphic image of the free module on its carrier.          *)
(* ------------------------------------------------------------------------- *)

let free_module_basis = new_definition
 `free_module_basis (r:A ring) (k:K->bool) i =
        RESTRICTION k (\j. if j = i then ring_1 r else ring_0 r)`;;

let FREE_MODULE_BASIS_IN_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool) i.
        free_module_basis r k i IN group_carrier(FST(free_module r k))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT1 FREE_MODULE; IN_ELIM_THM;
              free_module_basis] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
    SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:K}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `j:K` THEN ASM_CASES_TAC `j:K = i` THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let FREE_MODULE_BASIS_INJECTIVE = prove
 (`!(r:A ring) (k:K->bool) i j.
        ~trivial_ring r /\ i IN k /\
        free_module_basis r k i = free_module_basis r k j
        ==> i = j`,
  REWRITE_TAC[TRIVIAL_RING_10; free_module_basis; RESTRICTION_EXTENSION] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HAS_SIZE_IMAGE_FREE_MODULE_BASIS = prove
 (`!(r:A ring) (k:K->bool).
        ~trivial_ring r /\ FINITE k
        ==> IMAGE (free_module_basis r k) k HAS_SIZE CARD k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_SIZE] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
  ASM_MESON_TAC[FREE_MODULE_BASIS_INJECTIVE]);;

let MODULE_HOMOMORPHISM_FREE_MODULE = prove
 (`!r (k:K->bool) (H:C group) (e:A->C->C) v.
        module r (H,e) /\ (!i. i IN k ==> v i IN group_carrier H)
        ==> module_homomorphism r (free_module r k,(H,e))
              (\x. group_sum H k (\i. e (x i) (v i)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[free_module] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `\i:K. ring_module(r:A ring)`;
                 `H:C group`; `e:A->C->C`;
                 `\(i:K) (a:A). (e:A->C->C) a (v i)`]
                MODULE_HOMOMORPHISM_GROUP_SUM) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[ring_module; module_homomorphism] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT] THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP] THEN MODULE_ASM_SIMP_TAC[]);;

let GROUP_SUM_FREE_MODULE_BASIS = prove
 (`!r (k:K->bool) (H:C group) (e:A->C->C) v i.
        module r (H,e) /\ (!i. i IN k ==> v i IN group_carrier H) /\ i IN k
        ==> group_sum H k (\j. e (free_module_basis r k i j) (v j)) = v i`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum (H:C group) {i:K}
              (\j. (e:A->C->C) (free_module_basis r k i j) (v j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING] THEN
    X_GEN_TAC `j:K` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[free_module_basis; RESTRICTION] THEN MODULE_ASM_SIMP_TAC[];
    REWRITE_TAC[GROUP_SUM_SING; free_module_basis; RESTRICTION] THEN
    ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[]]);;

let RING_SUM_FREE_MODULE_BASIS_MUL = prove
 (`!(r:A ring) (s:K->bool) j x.
        j IN s /\ (!k. k IN s ==> x k IN ring_carrier r)
        ==> ring_sum r s (\k. ring_mul r (free_module_basis r s j k) (x k)) =
            x j`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r s (\k:K. if k = j then (x:K->A) j else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[free_module_basis; RESTRICTION] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA]]);;

let FREE_MODULE_EXPANSION = prove
 (`!(r:A ring) (k:K->bool) x.
        x IN group_carrier(FST(free_module r k))
        ==> group_sum (FST(free_module r k)) k
                      (\i. SND(free_module r k) (x i)
                           (free_module_basis r k i)) = x`,
  REPEAT GEN_TAC THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE_ALT] (ISPECL [`r:A ring`; `k:K->bool`]
         MODULE_FREE_MODULE)) THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE_ALT] (ISPECL [`r:A ring`; `k:K->bool`]
         FREE_MODULE_BASIS_IN_FREE_MODULE)) THEN
  REWRITE_TAC[FREE_MODULE_ALT] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `k:K->bool` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`sum_group k (\i:K. ring_additive_group(r:A ring))`;
                   `k:K->bool`;
                   `\i. RESTRICTION k (\j:K. ring_mul (r:A ring) (x i)
                                        (free_module_basis r k i j))`]
                  GROUP_SUM) THEN
    REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[IN];
    UNDISCH_TAC
     `(x:K->A) IN group_carrier (sum_group k (\i. ring_additive_group r))` THEN
    REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[IN];
    ALL_TAC] THEN
  X_GEN_TAC `j:K` THEN DISCH_TAC THEN
  UNDISCH_TAC
   `(x:K->A) IN group_carrier (sum_group k (\i. ring_additive_group r))` THEN
  REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
              RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`sum_group k (\i:K. ring_additive_group(r:A ring))`;
                 `ring_additive_group(r:A ring)`; `\z:K->A. z j`; `k:K->bool`;
                 `\i. RESTRICTION k (\j:K. ring_mul (r:A ring) (x i)
                                      (free_module_basis r k i j))`]
                GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ABELIAN_SUM_GROUP; ABELIAN_RING_ADDITIVE_GROUP] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`\i:K. ring_additive_group(r:A ring)`; `k:K->bool`;
                     `j:K`] GROUP_HOMOMORPHISM_SUM_PROJECTION) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
       (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `i:K` THEN
      ASM_CASES_TAC `(i:K) IN k` THEN ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
      DISCH_TAC THEN
      ASM_REWRITE_TAC[SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP;
                      RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `l:K` THEN DISCH_TAC THEN
      REWRITE_TAC[free_module_basis; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN SIMP_TAC[RING_MUL_LZERO; RING_0; RING_1];
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o BETA_RULE o
        SPECL [`(x:K->A) i`; `free_module_basis (r:A ring) (k:K->bool) i`] o
        MATCH_MP MODULE_SMUL) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  REWRITE_TAC[o_DEF] THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (ring_additive_group r) {j:K}
              (\i. ring_mul (r:A ring) (x i) (free_module_basis r k i j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING; RING_ADDITIVE_GROUP] THEN
    X_GEN_TAC `i:K` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[free_module_basis; RESTRICTION] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    REWRITE_TAC[GROUP_SUM_SING; RING_ADDITIVE_GROUP; free_module_basis;
                RESTRICTION] THEN
    ASM_SIMP_TAC[RING_MUL_RID]]);;

let FREE_MODULE_GROUP_SUM_BASIS = prove
 (`!(r:A ring) (k:K->bool) c.
        FINITE k /\ (!i. i IN k ==> c i IN ring_carrier r)
        ==> group_sum (FST(free_module r k)) k
              (\i. SND(free_module r k) (c i) (free_module_basis r k i)) =
            RESTRICTION k c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `RESTRICTION k (c:K->A)`]
        FREE_MODULE_EXPANSION) THEN
  ASM_SIMP_TAC[RESTRICTION_IN_FREE_MODULE] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION]);;

let MODULE_SPAN_FREE_MODULE_BASIS = prove
 (`!(r:A ring) (k:K->bool).
        module_span r (free_module r k) (IMAGE (free_module_basis r k) k) =
        group_carrier(FST(free_module r k))`,
  REPEAT GEN_TAC THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE_ALT] (ISPECL [`r:A ring`; `k:K->bool`]
         MODULE_FREE_MODULE)) THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE_ALT] (ISPECL [`r:A ring`; `k:K->bool`]
         FREE_MODULE_BASIS_IN_FREE_MODULE)) THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE_ALT] (ISPECL [`r:A ring`; `k:K->bool`]
         FREE_MODULE_EXPANSION)) THEN
  REWRITE_TAC[FREE_MODULE_ALT] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o C MATCH_MP (ASSUME
   `(x:K->A) IN group_carrier (sum_group k (\i. ring_additive_group r))`)) THEN
  FIRST_ASSUM(MP_TAC o
    SPEC `IMAGE (free_module_basis (r:A ring) (k:K->bool)) k` o
              MATCH_MP SUBMODULE_MODULE_SPAN) THEN
  REWRITE_TAC[submodule; subgroup_of] THEN STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPEC
   `\y:K->A. y IN module_span r
      (sum_group k (\i:K. ring_additive_group(r:A ring)),
       (\a (x:K->A). RESTRICTION k (\i. ring_mul r a (x i))))
      (IMAGE (free_module_basis r k) k)` GROUP_SUM_CLOSED)) THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `i:K` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o BETA_RULE o
    SPECL [`(x:K->A) i`; `free_module_basis (r:A ring) (k:K->bool) i`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `(x:K->A) IN group_carrier (sum_group k (\i. ring_additive_group r))` THEN
    REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                RING_ADDITIVE_GROUP] THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC(SET_RULE `!s. (x:K->A) IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `IMAGE (free_module_basis (r:A ring) (k:K->bool)) k` THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM SET_TAC[]]);;

let MODULE_HOMOMORPHISM_FREE_MODULE_EXPANSION = prove
 (`!r (k:K->bool) (H:C group) (e:A->C->C) h x.
        module r (H,e) /\
        module_homomorphism r (free_module r k,(H,e)) h /\
        x IN group_carrier(FST(free_module r k))
        ==> h x = group_sum H k (\i. e (x i) (h(free_module_basis r k i)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `x:K->A`] FREE_MODULE_EXPANSION) THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE_ALT] (ISPECL [`r:A ring`; `k:K->bool`]
         MODULE_FREE_MODULE)) THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE_ALT] (ISPECL [`r:A ring`; `k:K->bool`]
         FREE_MODULE_BASIS_IN_FREE_MODULE)) THEN
  REWRITE_TAC[FREE_MODULE_ALT; module_homomorphism] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
  UNDISCH_TAC
   `(x:K->A) IN group_carrier (sum_group k (\i. ring_additive_group r))` THEN
  REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
              RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`sum_group k (\i:K. ring_additive_group(r:A ring))`;
                 `H:C group`; `h:(K->A)->C`; `k:K->bool`;
                 `\i. RESTRICTION k (\j:K. ring_mul (r:A ring) (x i)
                                      (free_module_basis r k i j))`]
                GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ABELIAN_SUM_GROUP; ABELIAN_RING_ADDITIVE_GROUP] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
       (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `i:K` THEN
      ASM_CASES_TAC `(i:K) IN k` THEN ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
      DISCH_TAC THEN
      ASM_REWRITE_TAC[SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP;
                      RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `l:K` THEN DISCH_TAC THEN
      REWRITE_TAC[free_module_basis; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN SIMP_TAC[RING_MUL_LZERO; RING_0; RING_1];
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o BETA_RULE o
        SPECL [`(x:K->A) i`; `free_module_basis (r:A ring) (k:K->bool) i`] o
        MATCH_MP MODULE_SMUL) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPECL [`(x:K->A) i`; `free_module_basis (r:A ring) (k:K->bool) i`]) THEN
  ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISMS_EQ_FROM_FREE_MODULE = prove
 (`!r (k:K->bool) (M:C group#(A->C->C)) f g.
        module_homomorphism r (free_module r k,M) f /\
        module_homomorphism r (free_module r k,M) g /\
        (!i. i IN k
             ==> f(free_module_basis r k i) = g(free_module_basis r k i))
        ==> !x. x IN group_carrier(FST(free_module r k)) ==> f x = g x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `\i:K. ring_module (r:A ring)`;
                 `M:C group#(A->C->C)`; `f:(K->A)->C`; `g:(K->A)->C`]
        MODULE_HOMOMORPHISMS_EQ_FROM_SUM_MODULE) THEN
  ASM_REWRITE_TAC[GSYM free_module] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[RING_MODULE] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `a:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION k (\j:K. if j = i then a else ring_0 r) =
    SND(free_module (r:A ring) k) a (free_module_basis r k i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FREE_MODULE; free_module_basis; FUN_EQ_THM;
                RESTRICTION] THEN
    X_GEN_TAC `j:K` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
    RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism]) THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]]);;

(* In coordinates, an endomorphism h of free_module r s has                  *)
(* h(x)_j = sum_i x_i h(e_i)_j, where the e_i are the basis vectors.         *)
let FREE_MODULE_ENDOMORPHISM_COORDINATE = prove
 (`!(r:A ring) (s:K->bool) h x j.
        module_homomorphism r (free_module r s,free_module r s) h /\
        x IN group_carrier(FST(free_module r s)) /\ j IN s
        ==> h x j =
            ring_sum r s (\i. ring_mul r (x i) (h(free_module_basis r s i)
              j))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `u = {i:K | i IN s /\ ~((x:K->A) i = ring_0 r)}` THEN
  SUBGOAL_THEN
   `FINITE(u:K->bool) /\ u SUBSET s /\
    (!i. i IN s /\ ~(i IN u) ==> (x:K->A) i = ring_0 r) /\
    (!i. i IN s ==> (x:K->A) i IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:K->A) IN group_carrier(FST(free_module r s))` THEN
    REWRITE_TAC[CONJUNCT1 FREE_MODULE; IN_ELIM_THM] THEN
    EXPAND_TAC "u" THEN SIMP_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> (h:(K->A)->K->A) (free_module_basis r s i) IN
            group_carrier(FST(free_module r s))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> SND(free_module (r:A ring) (s:K->bool)) (x i)
              (h(free_module_basis r s i):K->A) IN
            group_carrier(FST(free_module r s))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (s:K->bool))`;
                   `SND(free_module (r:A ring) (s:K->bool))`] MODULE_SMUL) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:K->bool`;
                 `FST(free_module (r:A ring) (s:K->bool))`;
                 `SND(free_module (r:A ring) (s:K->bool))`;
                 `h:(K->A)->K->A`; `x:K->A`]
    MODULE_HOMOMORPHISM_FREE_MODULE_EXPANSION) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `group_sum (FST(free_module r s)) s
      (\i. SND(free_module r s) (x i) (h(free_module_basis r s i))) =
    group_sum (FST(free_module r s)) u
      (\i. SND(free_module (r:A ring) (s:K->bool)) ((x:K->A) i)
            ((h:(K->A)->K->A)(free_module_basis r s i)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (s:K->bool))`;
                   `SND(free_module (r:A ring) (s:K->bool))`]
      MODULE_0_SMUL) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum r s (\i. ring_mul r (x i) (h(free_module_basis r s i) j)) =
    ring_sum r u
     (\i. ring_mul r ((x:K->A) i)
                     ((h:(K->A)->K->A)(free_module_basis r s i) (j:K)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN
    MATCH_MP_TAC FREE_MODULE_COORDINATE THEN EXISTS_TAC `s:K->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN u
        ==> SND(free_module (r:A ring) (s:K->bool)) (x i)
              (h(free_module_basis r s i):K->A) IN
            group_carrier(FST(free_module r s))`
  MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[FREE_MODULE_ALT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:K->bool`; `\i:K. ring_additive_group(r:A ring)`;
                 `u:K->bool`;
                 `\i. RESTRICTION s
                        (\l. ring_mul r ((x:K->A) i)
                               ((h:(K->A)->K->A) (free_module_basis r s i)
                                 l))`;
                 `j:K`]
    GROUP_SUM_SUM_GROUP_COMPONENT) THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; RESTRICTION]);;

let FREE_MODULE_UNIVERSAL = prove
 (`!r (k:K->bool) (H:C group) (e:A->C->C) v.
        module r (H,e) /\ (!i. i IN k ==> v i IN group_carrier H)
        ==> ?h. module_homomorphism r (free_module r k,(H,e)) h /\
                (!i. i IN k ==> h(free_module_basis r k i) = v i) /\
                (!h'. module_homomorphism r (free_module r k,(H,e)) h' /\
                      (!i. i IN k ==> h'(free_module_basis r k i) = v i)
                      ==> !x. x IN group_carrier(FST(free_module r k))
                              ==> h' x = h x)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\x:K->A. group_sum (H:C group) k
                (\i. (e:A->C->C) (x i) ((v:K->C) i))` THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FREE_MODULE;
               GROUP_SUM_FREE_MODULE_BASIS] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `H:C group`; `e:A->C->C`;
                 `h':(K->A)->C`; `x:K->A`]
                MODULE_HOMOMORPHISM_FREE_MODULE_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]);;

let FREE_MODULE_LIFT = prove
 (`!r (k:K->bool) (N:B group#(A->B->B)) (M:C group#(A->C->C)) f g.
        module r N /\
        module_epimorphism r (N,M) f /\
        module_homomorphism r (free_module r k,M) g
        ==> ?h. module_homomorphism r (free_module r k,N) h /\
                (!x. x IN group_carrier(FST(free_module r k))
                     ==> h x IN group_carrier(FST N) /\ f(h x) = g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[group_image] o
    GEN_REWRITE_RULE I [MODULE_EPIMORPHISM]) THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> (@y. y IN group_carrier(FST(N:B group#(A->B->B))) /\
                 (f:B->C) y = (g:(K->A)->C)(free_module_basis (r:A ring) k i))
            IN group_carrier(FST N) /\
            f(@y. y IN group_carrier(FST N) /\
                  f y = g(free_module_basis (r:A ring) k i)) =
            g(free_module_basis (r:A ring) k i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> rand(concl th) = `g:(K->A)->C`)) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `free_module_basis (r:A ring) (k:K->bool) i` o
        CONJUNCT1) THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    UNDISCH_TAC `IMAGE (f:B->C) (group_carrier(FST(N:B group#(A->B->B)))) =
                 group_carrier(FST(M:C group#(A->C->C)))` THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `FST(N:B group#(A->B->B))`;
                 `SND(N:B group#(A->B->B))`;
                 `\i. @y. y IN group_carrier(FST(N:B group#(A->B->B))) /\
                          (f:B->C) y = (g:(K->A)->C)(free_module_basis (r:A
                              ring) k i)`]
    FREE_MODULE_UNIVERSAL) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:(K->A)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  EXISTS_TAC `h:(K->A)->B` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP
       MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> rand(concl th) = `h:(K->A)->B`)) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `M:C group#(A->C->C)`;
                   `(f:B->C) o (h:(K->A)->B)`; `g:(K->A)->C`]
      MODULE_HOMOMORPHISMS_EQ_FROM_FREE_MODULE) THEN
    ASM_SIMP_TAC[o_THM] THEN ANTS_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `N:B group#(A->B->B)` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `x:K->A`) THEN ASM_REWRITE_TAC[]]]);;

let MODULE_EPIMORPHISM_FREE_MODULE_CARRIER = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> module_epimorphism r (free_module r (group_carrier(FST M)),M)
             (\c. group_sum (FST M) (group_carrier(FST M))
                            (\y. SND M (c y) y))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  DISCH_TAC THEN REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE; FST] THEN
  MP_TAC(ISPECL [`r:A ring`; `group_carrier(G:B group)`; `G:B group`;
                 `e:A->B->B`; `\y:B. y`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    REWRITE_TAC[FST; SUBSET; FORALL_IN_IMAGE];
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    EXISTS_TAC `free_module_basis (r:A ring) (group_carrier(G:B group)) x` THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `group_carrier(G:B group)`; `G:B group`;
                   `e:A->B->B`; `\y:B. y`; `x:B`]
      GROUP_SUM_FREE_MODULE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* Products, direct sums and free modules over the integers. zmodule of a    *)
(* product, or of a direct sum, of groups is the product, or the direct sum, *)
(* of their modules. So the free module over the integers on a set k, the    *)
(* direct sum of copies of the integers, is isomorphic to the free abelian   *)
(* group on k as a module over the integers; on a finite set it is the       *)
(* product of copies of zmodule integer_group.                               *)
(* ------------------------------------------------------------------------- *)

let ZMODULE_PRODUCT_GROUP = prove
 (`!k (G:K->A group).
        zmodule(product_group k G) = product_module k (\i. zmodule(G i))`,
  REWRITE_TAC[zmodule; product_module; GROUP_ZPOW_PRODUCT_GROUP; ETA_AX]);;

let ZMODULE_SUM_GROUP = prove
 (`!k (G:K->A group).
        zmodule(sum_group k G) = sum_module k (\i. zmodule(G i))`,
  REWRITE_TAC[zmodule; sum_module; GROUP_ZPOW_SUM_GROUP; ETA_AX]);;

let ISOMORPHIC_FREE_MODULE_INTEGER_RING = prove
 (`!k:K->bool.
        isomorphic_module integer_ring
         (free_module integer_ring k,zmodule(free_abelian_group k))`,
  REWRITE_TAC[free_module; RING_MODULE_INTEGER_RING; GSYM ZMODULE_SUM_GROUP;
              isomorphic_module; MODULE_ISOMORPHISM_ZMODULE;
              GSYM isomorphic_group; ISOMORPHIC_SUM_INTEGER_GROUP]);;

let FREE_MODULE_INTEGER_RING_EQ_PRODUCT_MODULE = prove
 (`!X:Z->bool.
        FINITE X
        ==> free_module integer_ring X =
            product_module X (\x. zmodule integer_group)`,
  SIMP_TAC[free_module; sum_module; product_module; zmodule;
           SUM_GROUP_EQ_PRODUCT_GROUP; RING_MODULE_INTEGER_RING]);;

(* ------------------------------------------------------------------------- *)
(* Bilinear maps. module_bilinear r (M,N,P) b says that b is a module        *)
(* homomorphism in each argument, the other one being fixed in its carrier.  *)
(* Bilinear maps can be composed with homomorphisms on either side. The      *)
(* scalar multiplication of a module (also with the scalars in an ideal),    *)
(* the multiplication of an algebra, the products x i y j of the coordinates *)
(* of two free modules, and (x,y) |-> (y i x) from a module N and a free     *)
(* module to a direct sum of copies of N are bilinear.                       *)
(* ------------------------------------------------------------------------- *)

let module_bilinear = new_definition
 `module_bilinear (r:A ring)
        (M:B group#(A->B->B),N:C group#(A->C->C),P:D group#(A->D->D))
        (b:B->C->D) <=>
        (!y. y IN group_carrier(FST N)
             ==> module_homomorphism r (M,P) (\x. b x y)) /\
        (!x. x IN group_carrier(FST M)
             ==> module_homomorphism r (N,P) (b x))`;;

let MODULE_BILINEAR_PAIR = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) b.
        module_bilinear r ((G,e),(H,f),(P,g)) b <=>
        (!y. y IN group_carrier H
             ==> module_homomorphism r ((G,e),(P,g)) (\x. b x y)) /\
        (!x. x IN group_carrier G
             ==> module_homomorphism r ((H,f),(P,g)) (b x))`,
  REWRITE_TAC[module_bilinear]);;

(* Bilinearity written out: b maps into the carrier of P, and is additive    *)
(* and compatible with the scalars in each argument.                         *)
let MODULE_BILINEAR = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) b.
        module_bilinear r ((G,e),(H,f),(P,g)) b <=>
        (!x y. x IN group_carrier G /\ y IN group_carrier H
               ==> b x y IN group_carrier P) /\
        (!x x' y. x IN group_carrier G /\ x' IN group_carrier G /\
                  y IN group_carrier H
                  ==> b (group_mul G x x') y = group_mul P (b x y) (b x' y)) /\
        (!x y y'. x IN group_carrier G /\
                  y IN group_carrier H /\ y' IN group_carrier H
                  ==> b x (group_mul H y y') = group_mul P (b x y) (b x y')) /\
        (!a x y. a IN ring_carrier r /\
                 x IN group_carrier G /\ y IN group_carrier H
                 ==> b (e a x) y = g a (b x y)) /\
        (!a x y. a IN ring_carrier r /\
                 x IN group_carrier G /\ y IN group_carrier H
                 ==> b x (f a y) = g a (b x y))`,
  REWRITE_TAC[module_bilinear; module_homomorphism; GROUP_HOMOMORPHISM;
              SUBSET; FORALL_IN_IMAGE] THEN
  MESON_TAC[]);;

let MODULE_BILINEAR_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) b.
        module_bilinear r (M,N,P) b <=>
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> b x y IN group_carrier(FST P)) /\
        (!x x' y. x IN group_carrier(FST M) /\ x' IN group_carrier(FST M) /\
                  y IN group_carrier(FST N)
                  ==> b (group_mul (FST M) x x') y =
                      group_mul (FST P) (b x y) (b x' y)) /\
        (!x y y'. x IN group_carrier(FST M) /\
                  y IN group_carrier(FST N) /\ y' IN group_carrier(FST N)
                  ==> b x (group_mul (FST N) y y') =
                      group_mul (FST P) (b x y) (b x y')) /\
        (!a x y. a IN ring_carrier r /\
                 x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                 ==> b (SND M a x) y = SND P a (b x y)) /\
        (!a x y. a IN ring_carrier r /\
                 x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                 ==> b x (SND N a y) = SND P a (b x y))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; MODULE_BILINEAR]);;

let MODULE_BILINEAR_EQ = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) b b'.
        module r (G,e) /\ module r (H,f) /\
        module_bilinear r ((G,e),(H,f),(P,g)) b /\
        (!x y. x IN group_carrier G /\ y IN group_carrier H ==> b' x y = b x y)
        ==> module_bilinear r ((G,e),(H,f),(P,g)) b'`,
  REWRITE_TAC[MODULE_BILINEAR] THEN REPEAT STRIP_TAC THEN
  MODULE_ASM_SIMP_TAC[GROUP_MUL]);;

let MODULE_BILINEAR_SWAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) b.
        module_bilinear r (M,N,P) b
        ==> module_bilinear r (N,M,P) (\y x. b x y)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[module_bilinear; ETA_AX] THEN MESON_TAC[]);;

let MODULE_BILINEAR_COMPOSE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) (P:L group#(A->L->L)) u v b.
        module_homomorphism r (M,M') u /\ module_homomorphism r (N,N') v /\
        module_bilinear r (M',N',P) b
        ==> module_bilinear r (M,N,P) (\x y. b (u x) (v y))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `G':D group`; `e':A->D->D`; `H':E group`; `f':A->E->E`; `P:L group`;
    `g:A->L->L`] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[module_bilinear] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (u:B->D) x IN group_carrier G') /\
    (!y. y IN group_carrier H ==> (v:C->E) y IN group_carrier H')`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\x. (b:D->E->L) ((u:B->D) x) ((v:C->E) y)) =
                  (\x'. b x' (v y)) o u` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(G':D group,e':A->D->D)` THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\y. (b:D->E->L) ((u:B->D) x) ((v:C->E) y)) =
                  b (u x) o v` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(H':E group,f':A->E->E)` THEN
    ASM_SIMP_TAC[]]);;

let MODULE_HOMOMORPHISM_COMPOSE_BILINEAR = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
     (Q:E group#(A->E->E)) b h.
        module_bilinear r (M,N,P) b /\ module_homomorphism r (P,Q) h
        ==> module_bilinear r (M,N,Q) (\x y. h(b x y))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `P:D group`; `g:A->D->D`; `Q:E group`; `q:A->E->E`] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[module_bilinear] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\x. (h:D->E) ((b:B->C->D) x y)) = h o (\x. b x y)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\y. (h:D->E) ((b:B->C->D) x y)) = h o b x`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC]] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `(P:D group,g:A->D->D)` THEN ASM_SIMP_TAC[]);;

(* A bilinear map on two finite linear combinations: h of the sum of the x u *)
(* times u and the sum of the y v times v is the sum over the pairs (u,v) of *)
(* x u y v times h u v.                                                      *)
let MODULE_BILINEAR_GROUP_SUM_SMUL = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
     h b c (x:B->A) (y:C->A).
        module r M /\ module r N /\ module r P /\
        module_bilinear r (M,N,P) h /\
        FINITE b /\ b SUBSET group_carrier(FST M) /\
        FINITE c /\ c SUBSET group_carrier(FST N) /\
        (!u. u IN b ==> x u IN ring_carrier r) /\
        (!v. v IN c ==> y v IN ring_carrier r)
        ==> h (group_sum (FST M) b (\u. SND M (x u) u))
              (group_sum (FST N) c (\v. SND N (y v) v)) =
            group_sum (FST P) (b CROSS c)
             (\(u,v). SND P (ring_mul r (x u) (y v)) (h u v))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `Q:D group`; `d:A->D->D`; `h:B->C->D`; `b:B->bool`; `c:C->bool`;
    `x:B->A`; `y:C->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [module_bilinear]) THEN
  REWRITE_TAC[FST] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "l") (LABEL_TAC "r")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_BILINEAR]) THEN
  SUBGOAL_THEN `abelian_group(Q:D group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a z. a IN ring_carrier r /\ z IN group_carrier Q
          ==> (d:A->D->D) a z IN group_carrier Q`
  ASSUME_TAC THENL [ASM_MESON_TAC[MODULE_SMUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `Q:D group`;
                 `d:A->D->D`;
                 `\u:B. (h:B->C->D) u (group_sum H c (\v. f ((y:C->A) v) v))`;
                 `b:B->bool`; `x:B->A`]
    MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "l" MATCH_MP_TAC THEN
    REWRITE_TAC[GROUP_SUM];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (Q:D group) b
     (\u. group_sum Q c
           (\v. (d:A->D->D) (ring_mul r ((x:B->A) u) ((y:C->A) v))
                ((h:B->C->D) u v)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `u:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`; `Q:D group`;
                   `d:A->D->D`; `(h:B->C->D) u`; `c:C->bool`; `y:C->A`]
      MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "r" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`Q:D group`; `Q:D group`; `(d:A->D->D) ((x:B->A) u)`; `c:C->bool`;
      `\v. (d:A->D->D) ((y:C->A) v) ((h:B->C->D) u v)`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT] THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
        EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `v:C` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`r:A ring`; `Q:D group`; `d:A->D->D`] MODULE_MUL_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_SUM_PRODUCT o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CROSS]]);;

let MODULE_BILINEAR_RING_MODULE = prove
 (`!r G (e:A->B->B).
        module r (G,e) ==> module_bilinear r (ring_module r,(G,e),(G,e)) e`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_module; MODULE_BILINEAR; RING_ADDITIVE_GROUP] THEN
  MODULE_ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
  ASM_REWRITE_TAC[]);;

let MODULE_BILINEAR_RING_IDEAL = prove
 (`!r j (M:B group#(A->B->B)).
        ring_ideal r j /\ module r M
        ==> module_bilinear r (module_on (ring_module r) j,M,M) (SND M)`,
  REWRITE_TAC[module_on; ring_module; FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `j:A->bool`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[module_on; ring_module; FST; SND] o
    MATCH_MP MODULE_RING_IDEAL) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated (ring_additive_group r) (j:A->bool),
      ring_mul r:A->A->A)`;
    `(G:B group,e:A->B->B)`;
    `(ring_additive_group r:A group,ring_mul r:A->A->A)`;
    `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`;
    `\x:A. x`; `\x:B. x`; `e:A->B->B`] MODULE_BILINEAR_COMPOSE) THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[module_monomorphism]) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM ring_module] THEN
    MATCH_MP_TAC MODULE_BILINEAR_RING_MODULE THEN ASM_REWRITE_TAC[]]);;

let MODULE_BILINEAR_ALGEBRA_MODULE_MUL = prove
 (`!r w (u:A->D).
        ring_homomorphism(r,w) u
        ==> module_bilinear r
             (algebra_module (r,w) u,algebra_module (r,w) u,
              algebra_module (r,w) u)
             (ring_mul w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!c. c IN ring_carrier r ==> (u:A->D) c IN ring_carrier w`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[MODULE_BILINEAR_GEN; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB; RING_ADD_RDISTRIB] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_AC; RING_MUL]);;

let MODULE_BILINEAR_FREE_MODULE_CROSS = prove
 (`!(r:A ring) (k:K->bool) (l:L->bool).
        module_bilinear r
         (free_module r k,free_module r l,free_module r (k CROSS l))
         (\x y. RESTRICTION (k CROSS l)
                 (\p. ring_mul r (x(FST p)) (y(SND p))))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(free_module (r:A ring) (k:K->bool))`;
    `SND(free_module (r:A ring) (k:K->bool))`;
    `FST(free_module (r:A ring) (l:L->bool))`;
    `SND(free_module (r:A ring) (l:L->bool))`;
    `FST(free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool)))`;
    `SND(free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool)))`;
    `\x y. RESTRICTION ((k:K->bool) CROSS (l:L->bool))
             (\p. ring_mul (r:A ring) ((x:K->A)(FST p)) ((y:L->A)(SND p)))`]
   MODULE_BILINEAR) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CONJUNCT1 FREE_MODULE; FREE_MODULE;
              IN_ELIM_THM] THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; FORALL_PAIR_THM; IN_CROSS] THEN
  SIMP_TAC[RESTRICTION; IN_CROSS] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB; RING_ADD_RDISTRIB;
               RING_MUL_ASSOC] THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{i | i IN k /\ ~((x:K->A) i = ring_0 r)} CROSS
      {j | j IN l /\ ~((y:L->A) j = ring_0 r)}` THEN
    ASM_SIMP_TAC[FINITE_CROSS] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`i:K`; `j:L`] THEN
    ASM_CASES_TAC `(i:K) IN k` THEN ASM_CASES_TAC `(j:L) IN l` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_MUL_LZERO; RING_MUL_RZERO];
    REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]]);;

let FREE_MODULE_BASIS_CROSS = prove
 (`!(r:A ring) (k:K->bool) (l:L->bool) i j.
        RESTRICTION (k CROSS l)
          (\p. ring_mul r (free_module_basis r k i (FST p))
                          (free_module_basis r l j (SND p))) =
        free_module_basis r (k CROSS l) (i,j)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[free_module_basis; RESTRICTION_EXTENSION; FORALL_PAIR_THM;
              IN_CROSS] THEN
  SIMP_TAC[RESTRICTION; PAIR_EQ] THEN REPEAT STRIP_TAC THEN
  REPEAT COND_CASES_TAC THEN
  SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_MUL_RZERO; RING_0; RING_1] THEN
  ASM_MESON_TAC[]);;

let MODULE_BILINEAR_FREE_MODULE_SUM_MODULE = prove
 (`!r (N:B group#(A->B->B)) (k:K->bool).
        module r N
        ==> module_bilinear r (N,free_module r k,sum_module k (\i. N))
              (\x y. RESTRICTION k (\i. SND N (y i) x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULE_BILINEAR_GEN] THEN
  REWRITE_TAC[sum_module; CONJUNCT1 FREE_MODULE; FREE_MODULE;
              SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
              FST; SND] THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
              RESTRICTION_EXTENSION] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [CONJ_TAC THENL [SIMP_TAC[RESTRICTION] THEN MODULE_NORM_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{i | i IN k /\ ~((y:K->A) i = ring_0 r)}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `i:K` THEN ASM_CASES_TAC `(i:K) IN k` THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_THEN SUBST1_TAC THEN
    MODULE_NORM_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  SIMP_TAC[RESTRICTION] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  MODULE_NORM_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Exact sequences of modules. module_exactness r (M,N,P) (f,g) says that f  *)
(* and g are homomorphisms and the image of f is the kernel of g; a short    *)
(* exact sequence has in addition a monomorphism f and an epimorphism g.     *)
(* Then the four lemmas, the five lemma, the short five lemma and the        *)
(* splitting lemma.                                                          *)
(* ------------------------------------------------------------------------- *)

let module_exactness = new_definition
 `module_exactness (r:A ring)
        (M:B group#(A->B->B),N:C group#(A->C->C),P:D group#(A->D->D))
        (f:B->C,g:C->D) <=>
        module_homomorphism r (M,N) f /\
        module_homomorphism r (N,P) g /\
        group_image (FST M,FST N) f = group_kernel (FST N,FST P) g`;;

let MODULE_EXACTNESS_PAIR = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) G'' (e'':A->D->D) f g.
        module_exactness r ((G,e),(G',e'),(G'',e'')) (f,g) <=>
        module_homomorphism r ((G,e),(G',e')) f /\
        module_homomorphism r ((G',e'),(G'',e'')) g /\
        group_image (G,G') f = group_kernel (G',G'') g`,
  REWRITE_TAC[module_exactness]);;

let short_exact_module_sequence = new_definition
 `short_exact_module_sequence (r:A ring)
        (M:B group#(A->B->B),N:C group#(A->C->C),P:D group#(A->D->D))
        (f:B->C,g:C->D) <=>
        module_monomorphism r (M,N) f /\
        module_exactness r (M,N,P) (f,g) /\
        module_epimorphism r (N,P) g`;;

let SHORT_EXACT_MODULE_SEQUENCE_PAIR = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) G'' (e'':A->D->D) f g.
        short_exact_module_sequence r ((G,e),(G',e'),(G'',e'')) (f,g) <=>
        module_monomorphism r ((G,e),(G',e')) f /\
        module_exactness r ((G,e),(G',e'),(G'',e'')) (f,g) /\
        module_epimorphism r ((G',e'),(G'',e'')) g`,
  REWRITE_TAC[short_exact_module_sequence]);;

let MODULE_EXACTNESS = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) G'' (e'':A->D->D) f g.
        module_exactness r ((G,e),(G',e'),(G'',e'')) (f,g) <=>
        module_homomorphism r ((G,e),(G',e')) f /\
        module_homomorphism r ((G',e'),(G'',e'')) g /\
        group_exactness (G,G',G'') (f,g)`,
  REWRITE_TAC[module_exactness; group_exactness; module_homomorphism] THEN
  SMT_TAC[]);;

let MODULE_EXACTNESS_IMP_GROUP_EXACTNESS = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) (M'':D group#(A->D->D))
     f g.
        module_exactness r (M,M',M'') (f,g)
        ==> group_exactness (FST M,FST M',FST M'') (f,g)`,
  REWRITE_TAC[FORALL_PAIR_THM; MODULE_EXACTNESS; FST] THEN SIMP_TAC[]);;

let MODULE_EXACTNESS_EQ = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
    f g f' g'.
        module r M /\ module r N /\
        module_exactness r (M,N,P) (f,g) /\
        (!x. x IN group_carrier(FST M) ==> f' x = f x) /\
        (!y. y IN group_carrier(FST N) ==> g' y = g y)
        ==> module_exactness r (M,N,P) (f',g')`,
  REWRITE_TAC[FORALL_PAIR_THM; module_exactness; FST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN ASM_SMT_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN ASM_SMT_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN
    REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_IMAGE;
                IN_ELIM_THM] THEN
    ASM_SMT_TAC[]]);;

let MODULE_EXACTNESS_TRIVIAL_SURJECTIVE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
     module_exactness r (M,N,P) (f,g) /\ trivial_group(FST P)
     ==> IMAGE f (group_carrier(FST M)) = group_carrier(FST N)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
      [module_exactness]) THEN
  REWRITE_TAC[group_image; group_kernel] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) SUBST1_TAC)) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [trivial_group]) THEN
  SIMP_TAC[IN_SING; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

(* If g is a section of f, that is f(g y) = y, then x |-> x - g(f x) and f   *)
(* form an exact pair: the image of the first map is the kernel of f.        *)
let MODULE_EXACTNESS_RETRACTION = prove
 (`!r H (e:A->C->C) G (e':A->B->B) f g.
        module r (H,e) /\
        module_homomorphism r ((H,e),(G,e')) f /\
        module_homomorphism r ((G,e'),(H,e)) g /\
        (!y. y IN group_carrier G ==> f(g y) = y)
        ==> module_exactness r ((H,e),(H,e),(G,e'))
             ((\x. group_mul H x (group_inv H (g(f x)))),f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_exactness] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[module_homomorphism; group_homomorphism; SUBSET;
                 FORALL_IN_IMAGE] o
    check (fun th -> rand(concl th) = `f:C->B`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[module_homomorphism; group_homomorphism; SUBSET;
                 FORALL_IN_IMAGE] o
    check (fun th -> rand(concl th) = `g:B->C`)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_MUL THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
    REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\x. group_inv H ((g:B->C) ((f:C->B) x))) = group_inv H o g o f`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `H:C group` THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `G:B group` THEN
        ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM];
        ASM_MESON_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION;
                      MODULE_IMP_ABELIAN_GROUP]];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_SMUL_INV
        (ASSUME `module r (H:C group,e:A->C->C)`))]];
    REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_IMAGE;
                IN_ELIM_THM] THEN
    X_GEN_TAC `z:C` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:C` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(g:B->C) (f(x:C)) IN group_carrier H` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_RINV];
      STRIP_TAC THEN EXISTS_TAC `z:C` THEN
      ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID]]]);;

let SHORT_EXACT_MODULE_SEQUENCE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) G'' (e'':A->D->D) f g.
        short_exact_module_sequence r ((G,e),(G',e'),(G'',e'')) (f,g) <=>
        module_homomorphism r ((G,e),(G',e')) f /\
        module_homomorphism r ((G',e'),(G'',e'')) g /\
        short_exact_sequence (G,G',G'') (f,g)`,
  REWRITE_TAC[short_exact_module_sequence; module_exactness;
              module_monomorphism; module_epimorphism;
              short_exact_sequence; group_exactness] THEN
  SMT_TAC[group_monomorphism; group_epimorphism]);;

(* A short exact sequence in terms of elements: u is injective, v o u is     *)
(* zero, the kernel of v lies in the image of u, and v is onto.              *)
let SHORT_EXACT_MODULE_SEQUENCE_ELEMENTWISE = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     u v.
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> (!a a'. a IN group_carrier(FST M1) /\
                    a' IN group_carrier(FST M1) /\ u a = u a'
                    ==> a = a') /\
            (!a. a IN group_carrier(FST M1)
                 ==> v(u a) = group_id(FST M3)) /\
            (!b. b IN group_carrier(FST M2) /\ v b = group_id(FST M3)
                 ==> ?a. a IN group_carrier(FST M1) /\ u a = b) /\
            (!c. c IN group_carrier(FST M3)
                 ==> ?b. b IN group_carrier(FST M2) /\ v b = c)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[short_exact_module_sequence; MODULE_MONOMORPHISM_INJECTIVE;
              module_exactness; MODULE_EPIMORPHISM_SURJECTIVE] THEN
  REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_IMAGE;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;

let SHORT_EXACT_MODULE_SEQUENCE_QUOTIENT = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) G'' (e'':A->D->D) f g.
        module r (G',e') /\
        short_exact_module_sequence r ((G,e),(G',e'),(G'',e'')) (f,g)
        ==> isomorphic_module r
             (quotient_module (G',e') (group_image (G,G') f),(G'',e''))`,
  REWRITE_TAC[short_exact_module_sequence; module_exactness] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FIRST_MODULE_EPIMORPHISM_THEOREM THEN ASM_REWRITE_TAC[]);;

let SHORT_EXACT_MODULE_SEQUENCE_SUBMODULE = prove
 (`!r G (e:A->B->B) n.
        module r (G,e) /\ submodule r (G,e) n
        ==> short_exact_module_sequence r
             ((subgroup_generated G n,e),(G,e),quotient_module (G,e) n)
             ((\x. x),right_coset G n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[quotient_module] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[module_epimorphism]) THEN
  ASM_SIMP_TAC[SHORT_EXACT_SEQUENCE_NORMAL_SUBGROUP] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM_INCLUSION]);;

let SHORT_EXACT_MODULE_SEQUENCE_TRIVIALITY = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     u v.
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> (trivial_group(FST M2) <=>
             trivial_group(FST M1) /\ trivial_group(FST M3))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  REWRITE_TAC[short_exact_module_sequence; module_exactness;
              module_monomorphism; module_epimorphism] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SHORT_EXACT_SEQUENCE_TRIVIALITY THEN
  MAP_EVERY EXISTS_TAC [`u:B->C`; `v:C->D`] THEN
  ASM_REWRITE_TAC[short_exact_sequence; group_exactness] THEN
  ASM_SMT_TAC[module_homomorphism]);;

(* A short exact sequence stays one when its three modules are replaced by   *)
(* isomorphic ones: here by isomorphisms h1 into the first module, f2 with   *)
(* the inverse h2 on the second, and f3 out of the third.                    *)
let SHORT_EXACT_MODULE_SEQUENCE_ISOMORPHISMS = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
    u v (N1:E group#(A->E->E)) (N2:L group#(A->L->L))
    (N3:Q group#(A->Q->Q)) h1 f2 h2 f3.
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        module_isomorphism r (N1,M1) h1 /\
        module_isomorphism r (M2,N2) f2 /\
        module_isomorphism r (N2,M2) h2 /\
        (!x. x IN group_carrier(FST M2) ==> h2(f2 x) = x) /\
        (!y. y IN group_carrier(FST N2) ==> f2(h2 y) = y) /\
        module_isomorphism r (M3,N3) f3
        ==> short_exact_module_sequence r (N1,N2,N3)
              (f2 o u o h1,f3 o v o h2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[short_exact_module_sequence; MODULE_MONOMORPHISM_INJECTIVE;
              MODULE_EPIMORPHISM; group_image; module_exactness;
              group_kernel] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    ASSUME_TAC(MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM th) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[GROUP_ISOMORPHISM]
     (MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM th)))) THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring)
      (N1:E group#(A->E->E),N2:L group#(A->L->L))
      ((f2:C->L) o (u:B->C) o (h1:E->B)) /\
    module_homomorphism r (N2,N3:Q group#(A->Q->Q))
      ((f3:D->Q) o (v:C->D) o (h2:L->C))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THENL
     [EXISTS_TAC `M2:C group#(A->C->C)`;
      EXISTS_TAC `M3:D group#(A->D->D)`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THENL
     [EXISTS_TAC `M1:B group#(A->B->B)`;
      EXISTS_TAC `M2:C group#(A->C->C)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun t ->
    MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (ASSUME t)) THEN DISCH_TAC)
   [`module_homomorphism (r:A ring)
      (N1:E group#(A->E->E),M1:B group#(A->B->B)) (h1:E->B)`;
    `module_homomorphism (r:A ring)
      (M1:B group#(A->B->B),M2:C group#(A->C->C)) (u:B->C)`;
    `module_homomorphism (r:A ring)
      (M2:C group#(A->C->C),M3:D group#(A->D->D)) (v:C->D)`;
    `module_homomorphism (r:A ring)
      (M2:C group#(A->C->C),N2:L group#(A->L->L)) (f2:C->L)`;
    `module_homomorphism (r:A ring)
      (N2:L group#(A->L->L),M2:C group#(A->C->C)) (h2:L->C)`;
    `module_homomorphism (r:A ring)
      (M3:D group#(A->D->D),N3:Q group#(A->Q->Q)) (f3:D->Q)`] THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [group_homomorphism]
   (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN (ASSUME
     `module_homomorphism (r:A ring)
       (M3:D group#(A->D->D),N3:Q group#(A->Q->Q)) (f3:D->Q)`))))) THEN
  DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[IMAGE_o] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      lhand(concl th) = `IMAGE (h1:E->B) (group_carrier(FST(N1:E
          group#(A->E->E))))`)) THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      lhand(concl th) = `IMAGE (u:B->C) (group_carrier(FST(M1:B
          group#(A->B->B))))`)) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:L` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:C` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[];
      STRIP_TAC THEN EXISTS_TAC `(h2:L->C) y` THEN ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `f3:D->Q`)) (concl th) && is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2)) THEN
      ASM_SIMP_TAC[GROUP_ID]];
    REWRITE_TAC[IMAGE_o] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      lhand(concl th) = `IMAGE (h2:L->C) (group_carrier(FST(N2:L
          group#(A->L->L))))`)) THEN
    ASM_REWRITE_TAC[]]);;

(* The scalars of integer_mod_ring n are integers, so what is a              *)
(* homomorphism, an isomorphism or a short exact sequence over the integers  *)
(* is one over integer_mod_ring n (whether or not the modules are modules    *)
(* over it).                                                                 *)
let MODULE_MAPS_INTEGER_MOD_RING = prove
 (`!n. (!(M:B group#(int->B->B)) (N:C group#(int->C->C)) f.
          module_homomorphism integer_ring (M,N) f
          ==> module_homomorphism (integer_mod_ring n) (M,N) f) /\
       (!(M:B group#(int->B->B)) (N:C group#(int->C->C)) f.
          module_isomorphism integer_ring (M,N) f
          ==> module_isomorphism (integer_mod_ring n) (M,N) f) /\
       (!(M1:B group#(int->B->B)) (M2:C group#(int->C->C))
         (M3:D group#(int->D->D)) u v.
          short_exact_module_sequence integer_ring (M1,M2,M3) (u,v)
          ==> short_exact_module_sequence (integer_mod_ring n) (M1,M2,M3)
               (u,v))`,
  REWRITE_TAC[FORALL_PAIR_THM; short_exact_module_sequence;
              module_monomorphism; module_epimorphism; module_exactness;
              module_isomorphism; module_isomorphisms;
              module_homomorphism; INTEGER_RING; IN_UNIV] THEN
  SIMP_TAC[] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]);;

(* The four lemmas, for a commutative diagram with the exact rows            *)
(* M1 -> M2 -> M3 -> M4 (f, g, h) and N1 -> N2 -> N3 -> N4 (f', g', h') and  *)
(* the vertical maps a, b, c, d. If a is an epimorphism and b and d are      *)
(* monomorphisms, then c is a monomorphism; if a and c are epimorphisms and  *)
(* d is a monomorphism, then b is an epimorphism.                            *)
let MODULE_FOUR_LEMMA_MONO = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     (M4:E group#(A->E->E)) (N1:F group#(A->F->F)) (N2:G group#(A->G->G))
     (N3:H group#(A->H->H)) (N4:I group#(A->I->I))
     f g h f' g' h' a b c d.
        module_epimorphism r (M1,N1) a /\
        module_monomorphism r (M2,N2) b /\
        module_homomorphism r (M3,N3) c /\
        module_monomorphism r (M4,N4) d /\
        module_exactness r (M1,M2,M3) (f,g) /\
        module_exactness r (M2,M3,M4) (g,h) /\
        module_exactness r (N1,N2,N3) (f',g') /\
        module_exactness r (N2,N3,N4) (g',h') /\
        (!x. x IN group_carrier(FST M1) ==> f'(a x) = b(f x)) /\
        (!y. y IN group_carrier(FST M2) ==> g'(b y) = c(g y)) /\
        (!z. z IN group_carrier(FST M3) ==> h'(c z) = d(h z))
        ==> module_monomorphism r (M3,N3) c`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `G2:C group`; `e2:A->C->C`;
    `G3:D group`; `e3:A->D->D`; `G4:E group`; `e4:A->E->E`;
    `H1:F group`; `k1:A->F->F`; `H2:G group`; `k2:A->G->G`;
    `H3:H group`; `k3:A->H->H`; `H4:I group`; `k4:A->I->I`;
    `f:B->C`; `g:C->D`; `h:D->E`; `f':F->G`; `g':G->H`; `h':H->I`;
    `a:B->F`; `b:C->G`; `c:D->H`; `d:E->I`] THEN
  REWRITE_TAC[module_epimorphism; module_monomorphism; module_exactness] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASSUM_LIST(fun ths ->
    MAP_EVERY
      (ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM)
      (filter (can (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM))
              ths)) THEN
  MP_TAC(ISPECL
   [`f:B->C`; `g:C->D`; `h:D->E`; `f':F->G`; `g':G->H`; `h':H->I`;
    `a:B->F`; `b:C->G`; `c:D->H`; `d:E->I`;
    `G1:B group`; `G2:C group`; `G3:D group`; `G4:E group`;
    `H1:F group`; `H2:G group`; `H3:H group`; `H4:I group`]
   FOUR_LEMMA_MONO) THEN
  ASM_REWRITE_TAC[group_exactness]);;

let MODULE_FOUR_LEMMA_EPI = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     (M4:E group#(A->E->E)) (N1:F group#(A->F->F)) (N2:G group#(A->G->G))
     (N3:H group#(A->H->H)) (N4:I group#(A->I->I))
     f g h f' g' h' a b c d.
        module_epimorphism r (M1,N1) a /\
        module_homomorphism r (M2,N2) b /\
        module_epimorphism r (M3,N3) c /\
        module_monomorphism r (M4,N4) d /\
        module_exactness r (M1,M2,M3) (f,g) /\
        module_exactness r (M2,M3,M4) (g,h) /\
        module_exactness r (N1,N2,N3) (f',g') /\
        module_exactness r (N2,N3,N4) (g',h') /\
        (!x. x IN group_carrier(FST M1) ==> f'(a x) = b(f x)) /\
        (!y. y IN group_carrier(FST M2) ==> g'(b y) = c(g y)) /\
        (!z. z IN group_carrier(FST M3) ==> h'(c z) = d(h z))
        ==> module_epimorphism r (M2,N2) b`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `G2:C group`; `e2:A->C->C`;
    `G3:D group`; `e3:A->D->D`; `G4:E group`; `e4:A->E->E`;
    `H1:F group`; `k1:A->F->F`; `H2:G group`; `k2:A->G->G`;
    `H3:H group`; `k3:A->H->H`; `H4:I group`; `k4:A->I->I`;
    `f:B->C`; `g:C->D`; `h:D->E`; `f':F->G`; `g':G->H`; `h':H->I`;
    `a:B->F`; `b:C->G`; `c:D->H`; `d:E->I`] THEN
  REWRITE_TAC[module_epimorphism; module_monomorphism; module_exactness] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASSUM_LIST(MAP_EVERY ASSUME_TAC o
    mapfilter (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM)) THEN
  MP_TAC(ISPECL
   [`f:B->C`; `g:C->D`; `h:D->E`; `f':F->G`; `g':G->H`; `h':H->I`;
    `a:B->F`; `b:C->G`; `c:D->H`; `d:E->I`;
    `G1:B group`; `G2:C group`; `G3:D group`; `G4:E group`;
    `H1:F group`; `H2:G group`; `H3:H group`; `H4:I group`]
   FOUR_LEMMA_EPI) THEN
  ASM_REWRITE_TAC[group_exactness]);;

(* The five lemma: in a commutative diagram with exact rows of five modules  *)
(* and the vertical maps a, b, c, d, e, if a is an epimorphism, b and d are  *)
(* isomorphisms and e is a monomorphism, then c is an isomorphism. The short *)
(* five lemma is the same for two short exact sequences. In both, the middle *)
(* map is a homomorphism out of a module (the hypotheses module r M3 and     *)
(* module r M2), so that it is an isomorphism of modules as soon as it is    *)
(* one of the groups.                                                        *)
let MODULE_FIVE_LEMMA = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     (M4:E group#(A->E->E)) (M5:F group#(A->F->F))
     (N1:G group#(A->G->G)) (N2:H group#(A->H->H)) (N3:I group#(A->I->I))
     (N4:J group#(A->J->J)) (N5:K group#(A->K->K))
     f g h k f' g' h' k' a b c d e.
        module r M3 /\
        module_epimorphism r (M1,N1) a /\
        module_isomorphism r (M2,N2) b /\
        module_homomorphism r (M3,N3) c /\
        module_isomorphism r (M4,N4) d /\
        module_monomorphism r (M5,N5) e /\
        module_exactness r (M1,M2,M3) (f,g) /\
        module_exactness r (M2,M3,M4) (g,h) /\
        module_exactness r (M3,M4,M5) (h,k) /\
        module_exactness r (N1,N2,N3) (f',g') /\
        module_exactness r (N2,N3,N4) (g',h') /\
        module_exactness r (N3,N4,N5) (h',k') /\
        (!x. x IN group_carrier(FST M1) ==> f'(a x) = b(f x)) /\
        (!y. y IN group_carrier(FST M2) ==> g'(b y) = c(g y)) /\
        (!z. z IN group_carrier(FST M3) ==> h'(c z) = d(h z)) /\
        (!w. w IN group_carrier(FST M4) ==> k'(d w) = e(k w))
        ==> module_isomorphism r (M3,N3) c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM MODULE_MONOMORPHISM_EPIMORPHISM] THEN
  ASM_REWRITE_TAC[module_monomorphism; module_epimorphism;
                  GROUP_MONOMORPHISM_EPIMORPHISM] THEN
  MP_TAC(ISPECL
   [`f:B->C`; `g:C->D`; `h:D->E`; `k:E->F`;
    `f':G->H`; `g':H->I`; `h':I->J`; `k':J->K`;
    `a:B->G`; `b:C->H`; `c:D->I`; `d:E->J`; `e:F->K`;
    `FST(M1:B group#(A->B->B))`; `FST(M2:C group#(A->C->C))`;
    `FST(M3:D group#(A->D->D))`; `FST(M4:E group#(A->E->E))`;
    `FST(M5:F group#(A->F->F))`;
    `FST(N1:G group#(A->G->G))`; `FST(N2:H group#(A->H->H))`;
    `FST(N3:I group#(A->I->I))`; `FST(N4:J group#(A->J->J))`;
    `FST(N5:K group#(A->K->K))`]
   FIVE_LEMMA) THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM)) THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_EXACTNESS_IMP_GROUP_EXACTNESS)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [module_epimorphism; module_monomorphism; module_homomorphism]) THEN
  ASM_REWRITE_TAC[]);;

let MODULE_SHORT_FIVE_LEMMA = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     (N1:E group#(A->E->E)) (N2:F group#(A->F->F)) (N3:G group#(A->G->G))
     f g f' g' a b c.
        module r M2 /\
        module_isomorphism r (M1,N1) a /\
        module_homomorphism r (M2,N2) b /\
        module_isomorphism r (M3,N3) c /\
        short_exact_module_sequence r (M1,M2,M3) (f,g) /\
        short_exact_module_sequence r (N1,N2,N3) (f',g') /\
        (!x. x IN group_carrier(FST M1) ==> f'(a x) = b(f x)) /\
        (!y. y IN group_carrier(FST M2) ==> g'(b y) = c(g y))
        ==> module_isomorphism r (M2,N2) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM MODULE_MONOMORPHISM_EPIMORPHISM] THEN
  ASM_REWRITE_TAC[module_monomorphism; module_epimorphism;
                  GROUP_MONOMORPHISM_EPIMORPHISM] THEN
  MP_TAC(ISPECL
   [`f:B->C`; `g:C->D`; `f':E->F`; `g':F->G`;
    `a:B->E`; `b:C->F`; `c:D->G`;
    `FST(M1:B group#(A->B->B))`; `FST(M2:C group#(A->C->C))`;
    `FST(M3:D group#(A->D->D))`;
    `FST(N1:E group#(A->E->E))`; `FST(N2:F group#(A->F->F))`;
    `FST(N3:G group#(A->G->G))`]
   SHORT_FIVE_LEMMA) THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [short_exact_module_sequence; module_exactness;
    module_epimorphism; module_monomorphism; module_homomorphism]) THEN
  ASM_REWRITE_TAC[short_exact_sequence; group_exactness]);;

(* The splitting lemma: if the epimorphism g of a short exact sequence has a *)
(* section g', the middle module is the product of the outer ones, by the    *)
(* map (x,z) |-> f x + g' z.                                                 *)
let MODULE_SPLITTING_LEMMA_RIGHT_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
     f g g'.
        module r M /\ module r N /\
        short_exact_module_sequence r (M,N,P) (f,g) /\
        module_homomorphism r (P,N) g' /\
        (!z. z IN group_carrier(FST P) ==> g(g' z) = z)
        ==> module_isomorphism r (prod_module M P,N)
             (\z. group_mul (FST N) (f(FST z)) (g'(SND z)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G':B group`; `e':A->B->B`; `G:C group`; `e:A->C->C`;
    `G'':D group`; `e'':A->D->D`; `f:B->C`; `g:C->D`; `g':D->C`] THEN
  REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (prod_module (G':B group,e':A->B->B) (G'':D group,e'':A->D->D),
      (G:C group,e:A->C->C))
     (\z. group_mul G ((f:B->C) (FST z)) ((g':D->C) (SND z)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_PROD_MODULE_SUM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ex" o REWRITE_RULE[group_image; group_kernel])) o
    GEN_REWRITE_RULE I [SHORT_EXACT_SEQUENCE]) THEN
  SUBGOAL_THEN
   `module r (prod_module (G':B group,e':A->B->B) (G'':D group,e'':A->D->D))`
   (fun th -> REWRITE_TAC[GSYM(MATCH_MP MODULE_MONOMORPHISM_EPIMORPHISM th)])
  THENL
   [ASM_REWRITE_TAC[MODULE_PROD_MODULE] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `(G:C group,e:A->C->C)`; `(G'':D group,e'':A->D->D)`;
      `g:C->D`] MODULE_EPIMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[module_epimorphism];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[module_monomorphism; module_epimorphism;
                  GROUP_MONOMORPHISM_EPIMORPHISM] THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM o
    REWRITE_RULE[prod_module] o check (fun th -> is_abs(rand(concl th)))) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM o
      check (fun th -> rand(concl th) = t)))
   [`g:C->D`; `g':D->C`] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [group_monomorphism]) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G' ==> (f:B->C) x IN group_carrier G) /\
    (!z. z IN group_carrier G'' ==> (g':D->C) z IN group_carrier G) /\
    (!y. y IN group_carrier G ==> (g:C->D) y IN group_carrier G'') /\
    (!a b. a IN group_carrier G /\ b IN group_carrier G
           ==> (g:C->D)(group_mul G a b) = group_mul G'' (g a) (g b)) /\
    (!a b. a IN group_carrier G /\ b IN group_carrier G
           ==> (g:C->D)(group_div G a b) = group_div G'' (g a) (g b)) /\
    (!x. x IN group_carrier G' ==> (g:C->D)((f:B->C) x) = group_id G'') /\
    (!y. y IN group_carrier G /\ (g:C->D) y = group_id G''
         ==> ?x. x IN group_carrier G' /\ (f:B->C) x = y)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[GROUP_HOMOMORPHISM_IN_CARRIER];
      ASM_MESON_TAC[GROUP_HOMOMORPHISM_IN_CARRIER];
      ASM_MESON_TAC[GROUP_HOMOMORPHISM_IN_CARRIER];
      ASM_MESON_TAC[GROUP_HOMOMORPHISM_MUL];
      ASM_MESON_TAC[GROUP_HOMOMORPHISM_DIV];
      USE_THEN "ex" MP_TAC THEN SET_TAC[];
      USE_THEN "ex" MP_TAC THEN SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[prod_module; FST; GROUP_ISOMORPHISM] THEN
  ASM_REWRITE_TAC[PROD_GROUP] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
      ASM_SIMP_TAC[GROUP_MUL];
      REWRITE_TAC[SUBSET; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
      X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `?x:B. x IN group_carrier G' /\
              (f:B->C) x = group_div G y ((g':D->C)((g:C->D) y))`
      (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_DIV; GROUP_DIV_REFL];
        SUBGOAL_THEN
         `(g:C->D) y IN group_carrier G'' /\
          (g':D->C) (g y) IN group_carrier G`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC [`x:B`; `(g:C->D) y`] THEN
        ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                     GROUP_MUL_LINV; GROUP_MUL_RID]]];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x1:B`; `z1:D`; `x2:B`; `z2:D`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `z1:D = z2` SUBST_ALL_TAC THENL
     [UNDISCH_TAC
       `group_mul G ((f:B->C) x1) ((g':D->C) z1) =
        group_mul G (f x2) (g' z2)` THEN
      DISCH_THEN(MP_TAC o AP_TERM `g:C->D`) THEN
      ASM_SIMP_TAC[GROUP_MUL_LID];
      REWRITE_TAC[] THEN ASM_MESON_TAC[GROUP_MUL_RCANCEL]]]);;

(* ------------------------------------------------------------------------- *)
(* Linear combinations. The span of a set s is the image of the free module  *)
(* on s under c |-> sum of c x times x: the finite linear combinations of s. *)
(* If a family b i (i in k) spans M and only its trivial linear combination  *)
(* is zero, then c |-> sum of c i times b i is an isomorphism from           *)
(* free_module r k onto M.                                                   *)
(* ------------------------------------------------------------------------- *)

(* A linear combination of linear combinations of the z w, collected by the  *)
(* z w: the sum over y of a y times (the sum over w of q y w times z w) is   *)
(* the sum over w of (the sum over y of a y q y w) times z w.                *)
let MODULE_GROUP_SUM_SMUL_EXPAND = prove
 (`!r G (e:A->B->B) b c (a:K->A) (q:K->L->A) (z:L->B).
        module r (G,e) /\ FINITE b /\ FINITE c /\
        (!y. y IN b ==> a y IN ring_carrier r) /\
        (!y w. y IN b /\ w IN c ==> q y w IN ring_carrier r) /\
        (!w. w IN c ==> z w IN group_carrier G)
        ==> group_sum G b (\y. e (a y) (group_sum G c (\w. e (q y w) (z w)))) =
            group_sum G c
             (\w. e (ring_sum r b (\y. ring_mul r (a y) (q y w))) (z w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  TRANS_TAC EQ_TRANS
   `group_sum G (b:K->bool)
     (\y. group_sum G (c:L->bool)
            (\w. (e:A->B->B) (ring_mul r (a y) (q y w)) (z w)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:B group`; `G:B group`; `(e:A->B->B) (a(y:K))`;
                   `c:L->bool`; `\w:L. (e:A->B->B) (q (y:K) w) (z w)`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_HOMOMORPHISM; SUBSET;
                   FORALL_IN_IMAGE] THEN
      MODULE_ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `w:L` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `b:K->bool`; `c:L->bool`;
                 `\y w. (e:A->B->B) (ring_mul r (a(y:K)) (q y (w:L))) (z w)`]
    ABELIAN_GROUP_SUM_SWAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[RING_MUL];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `w:L` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:K->bool`;
                 `\y. ring_mul (r:A ring) (a(y:K)) (q y (w:L))`; `(z:L->B) w`]
    MODULE_RING_SUM_SMUL) THEN
  ASM_SIMP_TAC[RING_MUL]);;

let MODULE_SPAN_FREE_MODULE_IMAGE = prove
 (`!r G (e:A->B->B) s.
        module r (G,e) /\ s SUBSET group_carrier G
        ==> module_span r (G,e) s =
            IMAGE (\c. group_sum G s (\x. e (c x) x))
                  (group_carrier(FST(free_module r s)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B->bool`; `G:B group`; `e:A->B->B`;
                 `\x:B. x`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
  ANTS_TAC THENL
   [ASM SET_TAC[]; REWRITE_TAC[FREE_MODULE_ALT] THEN DISCH_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`;
                     `sum_group s (\i:B. ring_additive_group(r:A ring))`;
                     `\a (x:B->A). RESTRICTION s
                                    (\i. ring_mul (r:A ring) a (x i))`;
                     `G:B group`; `e:A->B->B`;
                     `\c. group_sum (G:B group) s (\x. (e:A->B->B) (c x) x)`]
                    SUBMODULE_GROUP_IMAGE) THEN
      ASM_REWRITE_TAC[REWRITE_RULE[FREE_MODULE_ALT] MODULE_FREE_MODULE] THEN
      REWRITE_TAC[group_image];
      REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE] THEN
      X_GEN_TAC `x:B` THEN STRIP_TAC THEN
      EXISTS_TAC `free_module_basis (r:A ring) (s:B->bool) x` THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B->bool`; `x:B`]
                    FREE_MODULE_BASIS_IN_FREE_MODULE) THEN
      ASM_REWRITE_TAC[FREE_MODULE_ALT] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B->bool`; `G:B group`; `e:A->B->B`;
                     `\x:B. x`; `x:B`] GROUP_SUM_FREE_MODULE_BASIS) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[]]];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:B->A` THEN
    REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                RING_ADDITIVE_GROUP] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `s:B->bool`]
                  SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[submodule; subgroup_of] THEN STRIP_TAC THEN
    MATCH_MP_TAC(BETA_RULE(ISPEC
     `\y:B. y IN module_span r (G:B group,e:A->B->B) s` GROUP_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                                      `s:B->bool`] MODULE_SPAN_SUPERSET) THEN
    ASM SET_TAC[]]);;

let MODULE_SPAN_IMAGE_GROUP_SUM_TOTAL = prove
 (`!r G (e:A->B->B) (h:K->B) u z.
        module r (G,e) /\
        (!i. i IN u ==> h i IN group_carrier G) /\
        z IN module_span r (G,e) (IMAGE h u)
        ==> ?c. (!i. i IN u ==> c i IN ring_carrier r) /\
                z = group_sum G u (\i. e (c i) (h i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `IMAGE (h:K->B) u`;
                 `z:B`] MODULE_SPAN_FINITARY) THEN
  ASM_REWRITE_TAC[SUBSET_IMAGE_INJ] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `v:K->bool` STRIP_ASSUME_TAC)
     ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `IMAGE (h:K->B) v`]
    MODULE_SPAN_FREE_MODULE_IMAGE) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:B` o REWRITE_RULE[EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_IMAGE; CONJUNCT1 FREE_MODULE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i:K. if i IN v then (c:B->A) ((h:K->B) i) else ring_0 r` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SMT_TAC[RING_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `group_sum G (v:K->bool)
     (\i. (e:A->B->B) (if i IN v then (c:B->A) ((h:K->B) i) else ring_0 r)
                      (h i))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:B group`; `h:K->B`; `\x:B. (e:A->B->B) (c x) x`;
                   `v:K->bool`] GROUP_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[o_THM];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:K` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_0_SMUL) THEN
    ASM_SIMP_TAC[]]);;

let MODULE_ISOMORPHISM_FREE_MODULE_SUM = prove
 (`!r (M:B group#(A->B->B)) k (b:K->B).
        module r M /\ (!i. i IN k ==> b i IN group_carrier(FST M)) /\
        module_span r M (IMAGE b k) = group_carrier(FST M) /\
        (!x. (!i. i IN k ==> x i IN ring_carrier r) /\
             FINITE {i | i IN k /\ ~(x i = ring_0 r)} /\
             group_sum (FST M) k (\i. SND M (x i) (b i)) = group_id(FST M)
             ==> !i. i IN k ==> x i = ring_0 r)
        ==> module_isomorphism r (free_module r k,M)
              (\x. group_sum (FST M) k (\i. SND M (x i) (b i)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `k:K->bool`; `b:K->B`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `ring_0(r:A ring)`)) (concl th))) THEN
  DISCH_THEN(fun ind ->
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `G:B group`; `e:A->B->B`;
                 `b:K->B`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_FREE_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`]
    FREE_MODULE_BASIS_IN_FREE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[FREE_MODULE_ALT] THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM;
               GROUP_ISOMORPHISM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [SIMP_TAC[SUBSET; FORALL_IN_IMAGE; GROUP_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `module_span r (G,e) (IMAGE (b:K->B) k) SUBSET
      IMAGE (\x. group_sum G k (\i. (e:A->B->B) (x i) (b i)))
            (group_carrier(sum_group k (\i:K. ring_additive_group r)))`
    MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `(sum_group k (\i:K. ring_additive_group(r:A ring)),
                   (\a (x:K->A). RESTRICTION k (\i. ring_mul r a (x i))))` THEN
      ASM_SIMP_TAC[SUBMODULE_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE] THEN
    X_GEN_TAC `y:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `j:K` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `free_module_basis (r:A ring) k (j:K)` THEN
    ASM_SIMP_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_FREE_MODULE_BASIS THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `group_monomorphism (sum_group k (\i:K. ring_additive_group r),G)
       (\x. group_sum G k (\i. (e:A->B->B) (x i) (b i)))`
    MP_TAC THENL
     [REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`;
                     `k:K->bool`] (CONJUNCT1 FREE_MODULE)) THEN
      REWRITE_TAC[FREE_MODULE_ALT] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP; IN_ELIM_THM] THEN
      X_GEN_TAC `x:K->A` THEN STRIP_TAC THEN
      MP_TAC(SPEC `x:K->A` ind) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `k:K->bool` THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[IN]; ASM_SIMP_TAC[RESTRICTION]];
      REWRITE_TAC[group_monomorphism] THEN MESON_TAC[]]]));;

(* ------------------------------------------------------------------------- *)
(* Finitely generated modules: the modules that are the span of a finite     *)
(* set, that is, the epimorphic images of the free modules on finite sets.   *)
(* Finite generation passes to epimorphic images and quotients, and from the *)
(* outer modules of a short exact sequence to the middle one.                *)
(* ------------------------------------------------------------------------- *)

let finitely_generated_module = new_definition
 `finitely_generated_module (r:A ring) (M:B group#(A->B->B)) <=>
        ?s. FINITE s /\ s SUBSET group_carrier(FST M) /\
            module_span r M s = group_carrier(FST M)`;;

let FINITELY_GENERATED_MODULE_PAIR = prove
 (`!r G (e:A->B->B).
        finitely_generated_module r (G,e) <=>
        ?s. FINITE s /\ s SUBSET group_carrier G /\
            module_span r (G,e) s = group_carrier G`,
  REWRITE_TAC[finitely_generated_module]);;

let FINITE_IMP_FINITELY_GENERATED_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        FINITE(group_carrier(FST M)) ==> finitely_generated_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  DISCH_TAC THEN REWRITE_TAC[finitely_generated_module] THEN
  EXISTS_TAC `group_carrier(G:B group)` THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  SIMP_TAC[MODULE_SPAN_SUBSET; MODULE_SPAN_SUPERSET; SUBSET_REFL]);;

let FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\
        module_epimorphism r (M,N) f /\
        finitely_generated_module r M
        ==> finitely_generated_module r N`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`] THEN
  REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE;
              finitely_generated_module] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `IMAGE (f:B->C) s` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `f:B->C`; `s:B->bool`]
                MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[]);;

let ISOMORPHIC_MODULE_FINITE_GENERATION = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        isomorphic_module r (M,N)
        ==> (finitely_generated_module r M <=> finitely_generated_module r N)`,
  let lemma = prove
   (`!r G (e:A->B->B) H (e':A->C->C) f g.
          module_isomorphisms r ((G,e),(H,e')) (f,g) /\
          finitely_generated_module r (G,e)
          ==> finitely_generated_module r (H,e')`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[MODULE_ISOMORPHISMS_PAIR; FINITELY_GENERATED_MODULE_PAIR] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `group_homomorphism (G,H) (f:B->C) /\ group_homomorphism (H,G) (g:C->B)`
    MP_TAC THENL
     [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]; ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN EXISTS_TAC `IMAGE (f:B->C) s` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[MODULE_SPAN_SUBSET] THEN
    REWRITE_TAC[MODULE_SPAN_PAIR; SUBSET; IN_INTER; IN_INTERS;
                IN_ELIM_THM] THEN
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:C->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`;
                   `IMAGE (g:C->B) t`] MODULE_SPAN_MINIMAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN ASM_MESON_TAC[];
        ASM SET_TAC[]];
      ASM_REWRITE_TAC[]] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
    ASM SET_TAC[]) in
  REWRITE_TAC[FORALL_PAIR_THM; isomorphic_module; module_isomorphism] THEN
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] lemma) THENL
   [ASM_MESON_TAC[]; ASM_MESON_TAC[MODULE_ISOMORPHISMS_SYM]]);;

let FINITELY_GENERATED_QUOTIENT_MODULE = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ submodule r M n /\
        finitely_generated_module r M
        ==> finitely_generated_module r (quotient_module M n)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`]
                MODULE_QUOTIENT_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[quotient_module] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC
   [`(G:B group,e:A->B->B)`; `right_coset G (n:B->bool)`] THEN
  ASM_REWRITE_TAC[]);;

(* The middle module of a short exact sequence is finitely generated if the  *)
(* outer ones are: by the images of generators of the first and preimages of *)
(* generators of the third.                                                  *)
let FINITELY_GENERATED_MODULE_SHORT_EXACT_SEQUENCE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
        module r M /\ module r N /\
        short_exact_module_sequence r (M,N,P) (f,g) /\
        finitely_generated_module r M /\ finitely_generated_module r P
        ==> finitely_generated_module r N`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G':B group`; `e':A->B->B`; `G:C group`; `e:A->C->C`;
    `G'':D group`; `e'':A->D->D`; `f:B->C`; `g:C->D`] THEN
  REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE; finitely_generated_module; FST] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `t:D->bool` STRIP_ASSUME_TAC))))) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ex" o REWRITE_RULE[group_image; group_kernel])) o
    GEN_REWRITE_RULE I [SHORT_EXACT_SEQUENCE]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  SUBGOAL_THEN
   `?u. FINITE u /\ u SUBSET group_carrier G /\ t = IMAGE (g:C->D) u`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM FINITE_SUBSET_IMAGE] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM SUBST_ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:C group`; `e:A->C->C`; `G'':D group`;
                 `e'':A->D->D`; `g:C->D`; `u:C->bool`]
        MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G':B group`; `e':A->B->B`; `G:C group`;
                 `e:A->C->C`; `f:B->C`; `s:B->bool`]
        MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  EXISTS_TAC `IMAGE (f:B->C) s UNION u` THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; UNION_SUBSET] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[MODULE_SPAN_SUBSET] THEN
  ASM_SIMP_TAC[MODULE_SPAN_UNION] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?z. z IN module_span r (G:C group,e:A->C->C) u /\ (g:C->D) z = g y`
  (X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN
     `(g:C->D) y IN IMAGE g (module_span r (G:C group,e:A->C->C) u)`
    MP_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:C) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`group_div G y z:C`; `z:C`] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; GROUP_DIV; GROUP_DIV_REFL] THEN
  ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
               GROUP_MUL_RID]);;

let FINITELY_GENERATED_MODULE_SUBGROUP_GENERATED = prove
 (`!r G (e:A->B->B) s.
        submodule r (G,e) s
        ==> (finitely_generated_module r (subgroup_generated G s,e) <=>
             ?b. FINITE b /\ b SUBSET s /\ module_span r (G,e) b = s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finitely_generated_module] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT
   `(p /\ q ==> (r <=> r')) ==> (p /\ q /\ r <=> p /\ q /\ r')`) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[MODULE_SPAN_SUBGROUP_GENERATED]);;

let FINITELY_GENERATED_MODULE_TRIVIAL = prove
 (`!r (M:B group#(A->B->B)).
        trivial_group(FST M) ==> finitely_generated_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; finitely_generated_module] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  REWRITE_TAC[trivial_group] THEN DISCH_TAC THEN
  EXISTS_TAC `group_carrier(G:B group)` THEN
  SIMP_TAC[SUBSET_REFL; GSYM SUBSET_ANTISYM_EQ; MODULE_SPAN_SUBSET;
           MODULE_SPAN_SUPERSET] THEN
  ASM_REWRITE_TAC[FINITE_SING]);;

let FINITELY_GENERATED_RING_MODULE = prove
 (`!r:A ring. finitely_generated_module r (ring_module r)`,
  GEN_TAC THEN REWRITE_TAC[ring_module; finitely_generated_module] THEN
  REWRITE_TAC[GSYM ring_module; MODULE_SPAN_RING_MODULE;
              RING_ADDITIVE_GROUP] THEN
  EXISTS_TAC `{ring_1 r:A}` THEN
  SIMP_TAC[FINITE_SING; SING_SUBSET; RING_1; IDEAL_GENERATED_SING_EQ_CARRIER;
           RING_UNIT_1]);;

let FINITELY_GENERATED_QUOTIENT_RING_MODULE = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> finitely_generated_module r (quotient_module (ring_module r) j)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITELY_GENERATED_QUOTIENT_MODULE THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; SUBMODULE_RING_MODULE;
                  FINITELY_GENERATED_RING_MODULE]);;

let FINITELY_GENERATED_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool).
        FINITE k ==> finitely_generated_module r (free_module r k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finitely_generated_module] THEN
  EXISTS_TAC `IMAGE (free_module_basis (r:A ring) (k:K->bool)) k` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; MODULE_SPAN_FREE_MODULE_BASIS] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FREE_MODULE_BASIS_IN_FREE_MODULE]);;

let FINITELY_GENERATED_MODULE_EPIMORPHISM_FREE = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (finitely_generated_module r M <=>
             ?s:B->bool f.
                FINITE s /\ module_epimorphism r (free_module r s,M) f)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[finitely_generated_module] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`s:B->bool`;
      `\c. group_sum (G:B group) s (\x. (e:A->B->B) (c x) x)`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B->bool`; `G:B group`; `e:A->B->B`;
                   `\x:B. x`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
    ANTS_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[FREE_MODULE_ALT] THEN DISCH_TAC] THEN
    ASM_REWRITE_TAC
     [FREE_MODULE_ALT; module_epimorphism; group_epimorphism] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[module_homomorphism]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
                  MODULE_SPAN_FREE_MODULE_IMAGE) THEN
    ASM_REWRITE_TAC[FREE_MODULE_ALT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[FREE_MODULE_ALT]
     (ISPECL [`r:A ring`; `free_module (r:A ring) (s:B->bool)`]
             FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE)) THEN
    EXISTS_TAC `f:(B->A)->B` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FREE_MODULE_ALT]) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REWRITE_RULE[FREE_MODULE_ALT] MODULE_FREE_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B->bool`]
      FINITELY_GENERATED_FREE_MODULE) THEN
    ASM_REWRITE_TAC[FREE_MODULE_ALT]]);;

let FINITELY_GENERATED_MODULE_EPIMORPHISM_FREE_NUMSEG = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (finitely_generated_module r M <=>
             ?n f. module_epimorphism r (free_module r (1..n),M) f)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_SIMP_TAC[FINITELY_GENERATED_MODULE_EPIMORPHISM_FREE] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B->bool` (X_CHOOSE_THEN `f:(B->A)->B`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B->bool`] ISOMORPHIC_FREE_MODULE_NUMSEG) THEN
    ASM_REWRITE_TAC[isomorphic_module] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:(num->A)->(B->A)`
     (MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_EPIMORPHISM)) THEN
    UNDISCH_TAC
     `module_epimorphism r
       (free_module (r:A ring) (s:B->bool),M:B group#(A->B->B)) f` THEN
    REWRITE_TAC[module_epimorphism] THEN REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`CARD(s:B->bool)`; `(f:(B->A)->B) o (h:(num->A)->(B->A))`] THEN
    ASM_MESON_TAC[MODULE_HOMOMORPHISM_COMPOSE; GROUP_EPIMORPHISM_COMPOSE];
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `free_module (r:A ring) (1..n)`; `M:B group#(A->B->B)`;
      `f:(num->A)->B`] FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
                 FINITE_NUMSEG]]);;

(* A nontrivial finitely generated module is spanned by a submodule and one  *)
(* element outside it.                                                       *)
let FINITELY_GENERATED_MODULE_SPAN_INSERT = prove
 (`!r G (e:A->B->B).
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        ~trivial_group G
        ==> ?n x. submodule r (G,e) n /\ x IN group_carrier G /\ ~(x IN n) /\
                  module_span r (G,e) (x INSERT n) = group_carrier G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC)
                    ASSUME_TAC)) THEN
  UNDISCH_TAC
   `module_span r (G:B group,e:A->B->B) g = group_carrier G` THEN
  UNDISCH_TAC `(g:B->bool) SUBSET group_carrier G` THEN
  UNDISCH_TAC `FINITE(g:B->bool)` THEN
  SPEC_TAC(`g:B->bool`,`g:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[EMPTY_SUBSET] THEN DISCH_TAC THEN
    UNDISCH_TAC `~trivial_group(G:B group)` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    REWRITE_TAC[TRIVIAL_GROUP_SUBSET] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_TRIVIAL; INTER_EMPTY; EMPTY_SUBSET];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:B`; `h:B->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `module_span r (G:B group,e:A->B->B) h = group_carrier G` THENL
   [REMOVE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `h:B->bool`]
    MODULE_SPAN_SUPERSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`module_span r (G:B group,e:A->B->B) h`; `y:B`] THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(module_span r (G:B group,e:A->B->B) h = group_carrier G)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
    UNDISCH_TAC
     `module_span r (G:B group,e:A->B->B) (y INSERT h) = group_carrier G` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN ASM SET_TAC[];
    MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
    UNDISCH_TAC
     `module_span r (G:B group,e:A->B->B) (y INSERT h) = group_carrier G` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC MODULE_SPAN_MONO THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Colon ideals and colon submodules. The scalars that take an element, or   *)
(* the whole module, into a submodule form an ideal, and the elements that a *)
(* set of scalars takes into a submodule, or to zero, form a submodule.      *)
(* ------------------------------------------------------------------------- *)

let RING_IDEAL_MODULE_CONDUCTOR = prove
 (`!r (M:B group#(A->B->B)) k x.
        module r M /\ submodule r M k /\ x IN group_carrier(FST M)
        ==> ring_ideal r {a | a IN ring_carrier r /\ SND M a x IN k}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `k:B->bool`; `x:B`] THEN
  REWRITE_TAC[submodule] THEN STRIP_TAC THEN
  REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
  MODULE_ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
  ASM_SMT_TAC[subgroup_of; MODULE_SMUL; SUBSET]);;

let RING_IDEAL_MODULE_COLON = prove
 (`!r G (e:A->B->B) t.
        module r (G,e) /\ submodule r (G,e) t
        ==> ring_ideal r
             {c | c IN ring_carrier r /\
                  !x. x IN group_carrier G ==> e c x IN t}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_id G IN t /\
    (!x y:B. x IN t /\ y IN t ==> group_mul G x y IN t) /\
    (!x:B. x IN t ==> group_inv G x IN t) /\
    (!c x. c IN ring_carrier r /\ x IN t ==> (e:A->B->B) c x IN t)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; submodule]; ALL_TAC] THEN
  REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
  REPEAT STRIP_TAC THEN MODULE_ASM_SIMP_TAC[]);;

(* The scalars a for which a x lies in s + span t form an ideal: the         *)
(* coefficients that x can have in an element of the submodule s, up to the  *)
(* span of t.                                                                *)
let RING_IDEAL_MODULE_COORDINATE = prove
 (`!r G (e:A->B->B) s t x.
        module r (G,e) /\ submodule r (G,e) s /\ x IN group_carrier G
        ==> ring_ideal r {a | a IN ring_carrier r /\
                              ?m. m IN module_span r (G,e) t /\
                                  group_mul G (e a x) m IN s}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `s subgroup_of (G:B group) /\
    (!a y. a IN ring_carrier r /\ y IN s ==> (e:A->B->B) a y IN s)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[submodule]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G,(e:A->B->B)) t subgroup_of G /\
    (!a y. a IN ring_carrier r /\ y IN module_span r (G,e) t
           ==> e a y IN module_span r (G,e) t)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[submodule; SUBMODULE_MODULE_SPAN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN module_span r (G,(e:A->B->B)) t ==> y IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
  REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[RING_0];
    EXISTS_TAC `group_id G:B` THEN
    MODULE_ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID] THEN
    ASM_SMT_TAC[subgroup_of];
    X_GEN_TAC `a:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[RING_NEG] THEN EXISTS_TAC `group_inv G m:B` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G ((e:A->B->B) (ring_neg r a) x) (group_inv G m) =
      group_inv G (group_mul G (e a x) m)`
    SUBST1_TAC THENL
     [MODULE_ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV]; ALL_TAC] THEN
    ASM_SMT_TAC[subgroup_of];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n:B` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[RING_ADD] THEN EXISTS_TAC `group_mul G m n:B` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G ((e:A->B->B) (ring_add r a b) x) (group_mul G m n) =
      group_mul G (group_mul G (e a x) m) (group_mul G (e b x) n)`
    SUBST1_TAC THENL
     [MODULE_ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    ASM_SMT_TAC[subgroup_of];
    MAP_EVERY X_GEN_TAC [`c:A`; `a:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `(e:A->B->B) c m` THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `group_mul G ((e:A->B->B) (ring_mul r c a) x) (e c m) =
      e c (group_mul G (e a x) m)`
    SUBST1_TAC THENL [MODULE_ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]]);;

let SUBMODULE_IDEAL_COLON = prove
 (`!r G (e:A->B->B) n p.
        module r (G,e) /\ submodule r (G,e) n /\ p SUBSET ring_carrier r
        ==> submodule r (G,e)
              {w | w IN group_carrier G /\ !a. a IN p ==> e a w IN n} /\
            n SUBSET {w | w IN group_carrier G /\ !a. a IN p ==> e a w IN n}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [SUBMODULE_PAIR]) THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN
  TRY(MODULE_ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; IN_SUBGROUP_ID;
                          IN_SUBGROUP_INV; IN_SUBGROUP_MUL] THEN NO_TAC) THEN
  MAP_EVERY X_GEN_TAC [`b:A`; `w:B`] THEN STRIP_TAC THEN
  MODULE_ASM_SIMP_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    MODULE_SMUL_SMUL_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`a:A`; `b:A`; `w:B`]) THEN
  ASM_SIMP_TAC[]);;

let SUBMODULE_TORSION_BY_SET = prove
 (`!r G (e:A->B->B) u.
        module r (G,e) /\ u SUBSET ring_carrier r
        ==> submodule r (G,e)
              {m | m IN group_carrier G /\ !a. a IN u ==> e a m = group_id G}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `{group_id G:B}`;
                 `u:A->bool`] SUBMODULE_IDEAL_COLON) THEN
  ASM_SIMP_TAC[SUBMODULE_TRIVIAL; IN_SING]);;

(* ------------------------------------------------------------------------- *)
(* Annihilators. module_annihilator r M is the ideal of the scalars that     *)
(* kill every element of M. It is proper exactly when M is nontrivial,       *)
(* isomorphic modules have the same annihilator, and the annihilator of M/n  *)
(* is the ideal of the scalars that take M into n.                           *)
(* ------------------------------------------------------------------------- *)

let module_annihilator = new_definition
 `module_annihilator (r:A ring) (M:B group#(A->B->B)) =
        {a | a IN ring_carrier r /\
             !x. x IN group_carrier(FST M) ==> SND M a x = group_id(FST M)}`;;

let MODULE_ANNIHILATOR_PAIR = prove
 (`!r G (e:A->B->B).
        module_annihilator r (G,e) =
        {a | a IN ring_carrier r /\
             !x. x IN group_carrier G ==> e a x = group_id G}`,
  REWRITE_TAC[module_annihilator]);;

let RING_IDEAL_MODULE_ANNIHILATOR = prove
 (`!r (M:B group#(A->B->B)).
        module r M ==> ring_ideal r (module_annihilator r M)`,
  REWRITE_TAC[FORALL_PAIR_THM; MODULE_ANNIHILATOR_PAIR] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RING_IDEAL_MODULE_COLON o
    (fun th -> CONJ th (MATCH_MP SUBMODULE_TRIVIAL th))) THEN
  REWRITE_TAC[IN_SING]);;

let PROPER_MODULE_ANNIHILATOR = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (proper_ideal r (module_annihilator r M) <=>
             ~trivial_group(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM; trivial_group; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[PROPER_IDEAL; RING_IDEAL_MODULE_ANNIHILATOR] THEN
  REWRITE_TAC[module_annihilator; IN_ELIM_THM; RING_1] THEN
  FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP MODULE_1_SMUL th]) THEN
  REWRITE_TAC[EXTENSION; IN_SING] THEN
  MP_TAC(ISPEC `G:B group` GROUP_ID) THEN MESON_TAC[]);;

let ISOMORPHIC_MODULE_ANNIHILATOR = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        isomorphic_module r (M,N)
        ==> module_annihilator r M = module_annihilator r N`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism; module_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->C`
   (X_CHOOSE_THEN `g:C->B` STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th) THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [module_homomorphism] th))) THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID)) THEN
  REWRITE_TAC[module_annihilator; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `a:A` THEN ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let MODULE_ANNIHILATOR_SUM_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        module_annihilator r (sum_module k M) =
        {a | a IN ring_carrier r /\
             !i. i IN k ==> a IN module_annihilator r (M i)}`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN
  REWRITE_TAC[module_annihilator; sum_module; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `a:A` THEN ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN
  ASM_REWRITE_TAC[SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                  RESTRICTION_EXTENSION] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `RESTRICTION k
       (\j. if j = i then y else group_id((G:K->B group) j))`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[GROUP_ID];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:K}` THEN
        REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
        X_GEN_TAC `j:K` THEN ASM_SIMP_TAC[RESTRICTION] THEN MESON_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `i:K`) THEN ASM_SIMP_TAC[RESTRICTION]];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let MODULE_ANNIHILATOR_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module_annihilator r (prod_module M N) =
        module_annihilator r M INTER module_annihilator r N`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
  REWRITE_TAC[prod_module; module_annihilator; PROD_GROUP; EXTENSION;
              IN_INTER; IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS; PAIR_EQ;
              FST; SND] THEN
  X_GEN_TAC `a:A` THEN
  MP_TAC(ISPEC `G:B group` GROUP_ID) THEN
  MP_TAC(ISPEC `H:C group` GROUP_ID) THEN
  MESON_TAC[]);;

let MODULE_ANNIHILATOR_RING_MODULE = prove
 (`!r:A ring. module_annihilator r (ring_module r) = {ring_0 r}`,
  GEN_TAC THEN
  REWRITE_TAC[ring_module; module_annihilator; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `a:A` THEN EQ_TAC THENL
   [STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 r:A`) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID];
    DISCH_THEN SUBST1_TAC THEN SIMP_TAC[RING_0; RING_MUL_LZERO]]);;

let MODULE_ANNIHILATOR_QUOTIENT_MODULE = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ submodule r M n
        ==> module_annihilator r (quotient_module M n) =
            {a | a IN ring_carrier r /\
                 !x. x IN group_carrier(FST M) ==> SND M a x IN n}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G /\ n subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  REWRITE_TAC[quotient_module; module_annihilator] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    QUOTIENT_MODULE_SMUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `(e:A->B->B) a x`]
    RIGHT_COSET_EQ_SUBGROUP) THEN
  MODULE_ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The annihilator of an element: module_element_annihilator r M x is the    *)
(* ideal of the scalars that kill x.                                         *)
(* ------------------------------------------------------------------------- *)

let module_element_annihilator = new_definition
 `module_element_annihilator (r:A ring) (M:B group#(A->B->B)) x =
        {a | a IN ring_carrier r /\ SND M a x = group_id(FST M)}`;;

let IN_MODULE_ELEMENT_ANNIHILATOR = prove
 (`!r (M:B group#(A->B->B)) x a.
        a IN module_element_annihilator r M x <=>
        a IN ring_carrier r /\ SND M a x = group_id(FST M)`,
  REWRITE_TAC[module_element_annihilator; IN_ELIM_THM]);;

let MODULE_ELEMENT_ANNIHILATOR_SUBSET = prove
 (`!r (M:B group#(A->B->B)) x.
        module_element_annihilator r M x SUBSET ring_carrier r`,
  REWRITE_TAC[module_element_annihilator; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[]);;

let RING_IDEAL_MODULE_ELEMENT_ANNIHILATOR = prove
 (`!r (M:B group#(A->B->B)) x.
        module r M /\ x IN group_carrier(FST M)
        ==> ring_ideal r (module_element_annihilator r M x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `{group_id G:B}`; `x:B`]
    RING_IDEAL_MODULE_CONDUCTOR) THEN
  ASM_SIMP_TAC[SUBMODULE_TRIVIAL; FST; SND; IN_SING;
               module_element_annihilator]);;

let MODULE_ELEMENT_ANNIHILATOR_EQ_CARRIER = prove
 (`!r (M:B group#(A->B->B)) x.
        module r M /\ x IN group_carrier(FST M)
        ==> (module_element_annihilator r M x = ring_carrier r <=>
             x = group_id(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_MODULE_ELEMENT_ANNIHILATOR; FST; SND] THEN
  EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `ring_1 r:A`) THEN MODULE_ASM_SIMP_TAC[RING_1];
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `a:A` THEN
    ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN MODULE_ASM_SIMP_TAC[]]);;

let MODULE_ELEMENT_ANNIHILATOR_ID = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> module_element_annihilator r M (group_id(FST M)) = ring_carrier r`,
  SIMP_TAC[MODULE_ELEMENT_ANNIHILATOR_EQ_CARRIER; GROUP_ID]);;

let MODULE_ELEMENT_ANNIHILATOR_PRIME_NONZERO = prove
 (`!r (M:B group#(A->B->B)) x.
        module r M /\ prime_ideal r (module_element_annihilator r M x)
        ==> ~(x = group_id(FST M))`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC
   `prime_ideal r (module_element_annihilator r (M:B group#(A->B->B)) x)` THEN
  ASM_SIMP_TAC[MODULE_ELEMENT_ANNIHILATOR_ID] THEN
  MESON_TAC[PRIME_IDEAL_IMP_PSUBSET; PSUBSET_IRREFL]);;

let MODULE_ELEMENT_ANNIHILATOR_SMUL = prove
 (`!r (M:B group#(A->B->B)) b x.
        module r M /\ b IN ring_carrier r /\ x IN group_carrier(FST M)
        ==> module_element_annihilator r M (SND M b x) =
            {a | a IN ring_carrier r /\
                 ring_mul r a b IN module_element_annihilator r M x}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `b:A`; `x:B`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_MODULE_ELEMENT_ANNIHILATOR; IN_ELIM_THM;
              FST; SND] THEN
  X_GEN_TAC `a:A` THEN ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN
  MODULE_ASM_SIMP_TAC[RING_MUL]);;

let MODULE_ELEMENT_ANNIHILATOR_SMUL_PRIME = prove
 (`!r (M:B group#(A->B->B)) b x.
        module r M /\ b IN ring_carrier r /\ x IN group_carrier(FST M) /\
        prime_ideal r (module_element_annihilator r M x) /\
        ~(b IN module_element_annihilator r M x)
        ==> module_element_annihilator r M (SND M b x) =
            module_element_annihilator r M x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MODULE_ELEMENT_ANNIHILATOR_SMUL] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THENL
   [EQ_TAC THENL
     [ASM_MESON_TAC[prime_ideal];
      ASM_MESON_TAC[PRIME_IMP_RING_IDEAL; IN_RING_IDEAL_RMUL]];
    ASM_MESON_TAC[MODULE_ELEMENT_ANNIHILATOR_SUBSET; SUBSET]]);;

let MODULE_ELEMENT_ANNIHILATOR_MONOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f x.
        module r M /\ module_monomorphism r (M,N) f /\
        x IN group_carrier(FST M)
        ==> module_element_annihilator r N (f x) =
            module_element_annihilator r M x`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->C`; `x:B`] THEN
  REWRITE_TAC[module_monomorphism; module_homomorphism; group_monomorphism;
              group_homomorphism] THEN
  STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_MODULE_ELEMENT_ANNIHILATOR; FST; SND] THEN
  X_GEN_TAC `a:A` THEN ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(e':A->C->C) a (f x) = f((e:A->B->B) a x)` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[MODULE_SMUL; GROUP_ID]);;

let MODULE_ELEMENT_ANNIHILATOR_QUOTIENT_MODULE = prove
 (`!r (M:B group#(A->B->B)) n x.
        module r M /\ submodule r M n /\ x IN group_carrier(FST M)
        ==> module_element_annihilator r (quotient_module M n)
              (right_coset (FST M) n x) =
            {a | a IN ring_carrier r /\ SND M a x IN n}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `x:B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
  REWRITE_TAC[IN_MODULE_ELEMENT_ANNIHILATOR; IN_ELIM_THM; quotient_module;
              FST; SND] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
  ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RIGHT_COSET_EQ_SUBGROUP THEN ASM_REWRITE_TAC[] THEN
  MODULE_ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Cyclic modules. The quotient of r by an ideal j, as a module over r, has  *)
(* the operations of the quotient ring and the annihilator j, and is         *)
(* isomorphic to the algebra module of the quotient ring. The submodule rx   *)
(* that an element x spans is isomorphic to the quotient of r by the         *)
(* annihilator of x.                                                         *)
(* ------------------------------------------------------------------------- *)

(* The quotient r/j as a module over r in terms of the cosets of j in the    *)
(* additive group of r (QUOTIENT_MODULE_CLAUSES for r as a module over       *)
(* itself). QUOTIENT_RING_MODULE_OPERATIONS then says that these cosets are  *)
(* those of ring_coset, and that the carrier, the zero, the sums and the     *)
(* scalar multiples are those of quotient_ring r j.                          *)
let QUOTIENT_RING_MODULE_CLAUSES = prove
 (`!r (j:A->bool).
        ring_ideal r j
        ==> group_carrier(FST(quotient_module (ring_module r) j)) =
              {right_coset (ring_additive_group r) j y | y |
               y IN ring_carrier r} /\
            group_id(FST(quotient_module (ring_module r) j)) = j /\
            (!y z. y IN ring_carrier r /\ z IN ring_carrier r
                   ==> group_mul (FST(quotient_module (ring_module r) j))
                        (right_coset (ring_additive_group r) j y)
                        (right_coset (ring_additive_group r) j z) =
                       right_coset (ring_additive_group r) j
                        (ring_add r y z)) /\
            (!a y. a IN ring_carrier r /\ y IN ring_carrier r
                   ==> SND(quotient_module (ring_module r) j) a
                        (right_coset (ring_additive_group r) j y) =
                       right_coset (ring_additive_group r) j
                        (ring_mul r a y)) /\
            (!y. y IN ring_carrier r
                 ==> (right_coset (ring_additive_group r) j y = j <=>
                      y IN j)) /\
            (!y z. y IN ring_carrier r /\ z IN ring_carrier r
                   ==> (right_coset (ring_additive_group r) j y =
                        right_coset (ring_additive_group r) j z <=>
                        ring_sub r y z IN j))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                 `ring_mul r:A->A->A`; `j:A->bool`] QUOTIENT_MODULE_SMUL) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  ASM_REWRITE_TAC[SUBMODULE_RING_MODULE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(j:A->bool) subgroup_of ring_additive_group r /\
    j normal_subgroup_of ring_additive_group r`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                     `ring_mul r:A->A->A`; `j:A->bool`]
        SUBMODULE_IMP_SUBGROUP) THEN
      ASM_REWRITE_TAC[GSYM ring_module; SUBMODULE_RING_MODULE];
      SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_RING_ADDITIVE_GROUP]];
    ALL_TAC] THEN
  REWRITE_TAC[ring_module; quotient_module; FST; SND] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; RING_ADDITIVE_GROUP; GROUP_SETMUL_RIGHT_COSET;
               RIGHT_COSET_EQ_SUBGROUP; RIGHT_COSET_EQ] THEN
  REWRITE_TAC[group_div; RING_ADDITIVE_GROUP; ring_sub]);;

let QUOTIENT_RING_MODULE_OPERATIONS = prove
 (`!(l:L ring) j.
        ring_ideal l j
        ==> (!a. a IN ring_carrier l
                 ==> right_coset (ring_additive_group l) j a =
                     ring_coset l j a) /\
            group_carrier(FST(quotient_module (ring_module l) j)) =
            ring_carrier(quotient_ring l j) /\
            group_id(FST(quotient_module (ring_module l) j)) =
            ring_0(quotient_ring l j) /\
            (!u v. u IN ring_carrier(quotient_ring l j) /\
                   v IN ring_carrier(quotient_ring l j)
                   ==> group_mul (FST(quotient_module (ring_module l) j)) u v =
                       ring_add (quotient_ring l j) u v) /\
            (!c u. c IN ring_carrier l /\ u IN ring_carrier(quotient_ring l j)
                   ==> SND(quotient_module (ring_module l) j) c u =
                       ring_mul (quotient_ring l j) (ring_coset l j c) u)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier l
        ==> right_coset (ring_additive_group l) j a =
            ring_coset (l:L ring) j a`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:L` THEN DISCH_TAC THEN
    REWRITE_TAC[right_coset; ring_coset; group_setmul;
                RING_ADDITIVE_GROUP] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `z:L` THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `x':L`; EXISTS_TAC `x':L` THEN EXISTS_TAC `a:L`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_ADD_SYM THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `j:L->bool`] QUOTIENT_RING_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IMP_CONJ; RIGHT_FORALL_IMP_THM;
               FORALL_IN_GSPEC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    X_GEN_TAC `a:L` THEN DISCH_TAC THEN X_GEN_TAC `b:L` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_ADD; RING_ADD] THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_coset"
                                 with _ -> false)) (concl th) &&
        length(fst(strip_forall(concl th))) = 1
      then ASSUME_TAC(GSYM th) else failwith "no") THEN
    ASM_SIMP_TAC[RING_ADD; RING_SUB_REFL; IN_RING_IDEAL_0];
    X_GEN_TAC `c:L` THEN DISCH_TAC THEN X_GEN_TAC `a:L` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_MUL; RING_MUL] THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_coset"
                                 with _ -> false)) (concl th) &&
        length(fst(strip_forall(concl th))) = 1
      then ASSUME_TAC(GSYM th) else failwith "no") THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB_REFL; IN_RING_IDEAL_0]]);;

let MODULE_QUOTIENT_RING_MODULE = prove
 (`!r j:A->bool.
        ring_ideal r j ==> module r (quotient_module (ring_module r) j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_module] THEN
  MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                  SUBMODULE_RING_MODULE]);;

let GROUP_SUM_QUOTIENT_RING_MODULE = prove
 (`!r (j:A->bool) (g:K->A) s.
        ring_ideal r j /\ FINITE s /\ (!t. t IN s ==> g t IN ring_carrier r)
        ==> group_sum (FST(quotient_module (ring_module r) j)) s
             (\t. right_coset (ring_additive_group r) j (g t)) =
            right_coset (ring_additive_group r) j (ring_sum r s g)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] MODULE_QUOTIENT_RING_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP o
    MATCH_MP (MESON[PAIR]
     `module r (M:B group#(A->B->B)) ==> module r (FST M,SND M)`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] QUOTIENT_RING_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS);
                RING_SUM_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[RING_0; IN_RING_IDEAL_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `s:K->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
    lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_SUM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let MODULE_ANNIHILATOR_QUOTIENT_RING = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> module_annihilator r (quotient_module (ring_module r) j) = j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_annihilator] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QUOTIENT_RING_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `a:A` THEN
  EQ_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 r:A`) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL; RING_MUL_RID];
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_REWRITE_TAC[]]);;

let MODULE_ELEMENT_ANNIHILATOR_QUOTIENT_RING = prove
 (`!r j b:A.
        ring_ideal r j /\ b IN ring_carrier r
        ==> module_element_annihilator r (quotient_module (ring_module r) j)
              (right_coset (ring_additive_group r) j b) =
            {a | a IN ring_carrier r /\ ring_mul r a b IN j}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QUOTIENT_RING_MODULE_CLAUSES) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `a:A` THEN
  ASM_REWRITE_TAC[IN_MODULE_ELEMENT_ANNIHILATOR; IN_ELIM_THM] THEN
  ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_SIMP_TAC[RING_MUL]);;

let ISOMORPHIC_MODULE_QUOTIENT_RING_ALGEBRA_MODULE = prove
 (`!(r:A ring) j.
        ring_ideal r j
        ==> isomorphic_module r
             (quotient_module (ring_module r) j,
              algebra_module (r,quotient_ring r j) (ring_coset r j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[algebra_module] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_additive_group(r:A ring)`; `ring_mul(r:A ring)`;
    `ring_additive_group(quotient_ring r (j:A->bool))`;
    `\a x. ring_mul (quotient_ring r (j:A->bool)) (ring_coset r j a) x`;
    `ring_coset (r:A ring) j`] FIRST_MODULE_EPIMORPHISM_THEOREM) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET) THEN
    REWRITE_TAC[ring_epimorphism] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ring_module; MODULE_EPIMORPHISM_PAIR;
                 MODULE_HOMOMORPHISM_PAIR; group_epimorphism;
                 GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP;
                 RING_ADDITIVE_GROUP] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_MUL];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN AP_TERM_TAC THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
     [SYM(MATCH_MP RING_KERNEL_RING_COSET th)]) THEN
    REWRITE_TAC[group_kernel; ring_kernel; RING_ADDITIVE_GROUP]]);;

let ISOMORPHIC_MODULE_CYCLIC = prove
 (`!r G (e:A->B->B) x.
        module r (G,e) /\ x IN group_carrier G
        ==> isomorphic_module r
             (quotient_module (ring_module r)
                (module_element_annihilator r (G,e) x),
              (subgroup_generated G (module_span r (G,e) {x}),e))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_element_annihilator] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                 `ring_mul r:A->A->A`; `G:B group`; `e:A->B->B`;
                 `\c:A. (e:A->B->B) c x`]
    FIRST_MODULE_ISOMORPHISM_THEOREM) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ring_module; module_homomorphism; group_homomorphism;
                RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (ring_additive_group r,G) (\c:A. (e:A->B->B) c x) =
    {c | c IN ring_carrier r /\ e c x = group_id G}`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_kernel; RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_image (ring_additive_group r,G) (\c:A. (e:A->B->B) c x) =
    module_span r (G,e) {x}`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_image; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[MODULE_SPAN_SING] THEN SET_TAC[];
    REWRITE_TAC[]]);;

let MODULE_ISOMORPHISM_RING_MODULE_BIJ = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) x.
        module r (G,e) /\ x IN group_carrier G /\
        BIJ (\a. e a x) (ring_carrier r) (group_carrier G)
        ==> module_isomorphism r (ring_module r,(G,e)) (\a. e a x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `x:B`]
        MODULE_HOMOMORPHISM_RING_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM; MODULE_RING_MODULE;
               GROUP_ISOMORPHISM] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [module_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_MODULE; RING_ADDITIVE_GROUP] THEN
  UNDISCH_TAC `BIJ (\a. (e:A->B->B) a x) (ring_carrier r) (group_carrier G)`
  THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN SET_TAC[]);;

(* A nontrivial finitely generated module has a nontrivial cyclic quotient:  *)
(* M/n is isomorphic to r/j for some submodule n and some proper ideal j.    *)
let FINITELY_GENERATED_MODULE_CYCLIC_QUOTIENT = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ finitely_generated_module r M /\ ~trivial_group(FST M)
        ==> ?n j. submodule r M n /\ proper_ideal r j /\
                  isomorphic_module r
                   (quotient_module (ring_module r) j,quotient_module M n)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITELY_GENERATED_MODULE_SPAN_INSERT) THEN
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:B->bool`; `x:B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`n:B->bool`; `{a | a IN ring_carrier r /\ (e:A->B->B) a x IN n}`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[PROPER_IDEAL] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`; `x:B`]
        RING_IDEAL_MODULE_CONDUCTOR) THEN
      ASM_REWRITE_TAC[FST; SND];
      REWRITE_TAC[IN_ELIM_THM; RING_1] THEN MODULE_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_epimorphism r (ring_module r,quotient_module (G,e) n)
      (\a:A. right_coset G n ((e:A->B->B) a x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\a:A. right_coset G n ((e:A->B->B) a x)) =
        right_coset G n o (\a. e a x)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(G:B group,e:A->B->B)` THEN CONJ_TAC THENL
       [REWRITE_TAC[ring_module; module_homomorphism; group_homomorphism;
                    RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
        MODULE_ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
          MODULE_EPIMORPHISM_RIGHT_COSET) THEN
        ASM_SIMP_TAC[MODULE_EPIMORPHISM_SURJECTIVE]];
      ALL_TAC] THEN
    REWRITE_TAC[ring_module; quotient_module; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `c:B->bool` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(e:A->B->B) a x` THEN ASM_REWRITE_TAC[] THEN
      MODULE_ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`; `x:B`]
      MODULE_SPAN_INSERT_SUBMODULE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(e:A->B->B) a x IN group_carrier G /\ (w:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MODULE_ASM_SIMP_TAC[]; ASM_SMT_TAC[subgroup_of; SUBSET]];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G ((e:A->B->B) a x) w = group_mul G w (e a x)`
    SUBST1_TAC THENL [ASM_SMT_TAC[abelian_group]; ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL] THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (ring_additive_group r,FST(quotient_module (G,e) n))
      (\a:A. right_coset G n ((e:A->B->B) a x)) =
    {a | a IN ring_carrier r /\ e a x IN n}`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel; RING_ADDITIVE_GROUP; quotient_module; FST] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN
    ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RIGHT_COSET_EQ_SUBGROUP THEN ASM_REWRITE_TAC[] THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_additive_group r:A group`; `ring_mul r:A->A->A`;
    `FST(quotient_module (G:B group,e:A->B->B) n):(B->bool)group`;
    `SND(quotient_module (G:B group,e:A->B->B) n):A->(B->bool)->(B->bool)`;
    `\a:A. right_coset G n ((e:A->B->B) a x)`]
   FIRST_MODULE_EPIMORPHISM_THEOREM) THEN
  ASM_REWRITE_TAC[PAIR; GSYM ring_module; MODULE_RING_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* The Chinese remainder theorem. If a u + b v = 1 for some u and v, then    *)
(* r/(ab) is isomorphic to the product of r/(a) and r/(b); so the quotient   *)
(* of a Bezout ring by the product of finitely many pairwise coprime         *)
(* elements is isomorphic to the direct sum of the quotients by the          *)
(* elements. In a module over a Bezout ring, an element that such a product  *)
(* kills is in exactly one way a sum of elements that the factors kill.      *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHIC_QUOTIENT_RING_MODULE_COMAXIMAL = prove
 (`!r a b:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        (?u v. u IN ring_carrier r /\ v IN ring_carrier r /\
               ring_add r (ring_mul r a u) (ring_mul r b v) = ring_1 r)
        ==> isomorphic_module r
             (quotient_module (ring_module r)
               (ideal_generated r {ring_mul r a b}),
              prod_module
               (quotient_module (ring_module r) (ideal_generated r {a}))
               (quotient_module (ring_module r) (ideal_generated r {b})))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!c:A. c IN ring_carrier r
          ==> submodule r (ring_module r) (ideal_generated r {c}) /\
              ideal_generated r {c} subgroup_of ring_additive_group r /\
              ideal_generated r {c} normal_subgroup_of ring_additive_group r /\
              !x. x IN ideal_generated r {c} <=> ring_divides r c x`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[SUBMODULE_RING_MODULE; RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                     `ring_mul r:A->A->A`; `ideal_generated r {c:A}`]
        SUBMODULE_IMP_SUBGROUP) THEN
      REWRITE_TAC[GSYM ring_module; SUBMODULE_RING_MODULE;
                  RING_IDEAL_IDEAL_GENERATED];
      SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_RING_ADDITIVE_GROUP];
      ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated r {ring_mul r a b} =
    group_kernel
     (ring_additive_group r,
      FST(prod_module
           (quotient_module (ring_module r) (ideal_generated r {a}))
           (quotient_module (ring_module r) (ideal_generated r {b}))))
     (\x:A. right_coset (ring_additive_group r) (ideal_generated r {a}) x,
            right_coset (ring_additive_group r) (ideal_generated r {b}) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_kernel; prod_module; quotient_module;
                FST_RING_MODULE; PROD_GROUP; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    ASM_CASES_TAC `(x:A) IN ring_carrier r` THENL
     [ALL_TAC; ASM_SIMP_TAC[RING_MUL] THEN ASM_MESON_TAC[ring_divides]] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID; PAIR_EQ; RING_MUL] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; RING_ADDITIVE_GROUP] THEN
    EQ_TAC THENL
     [ASM_MESON_TAC[RING_DIVIDES_TRANS; RING_DIVIDES_RMUL; RING_DIVIDES_LMUL;
                    RING_DIVIDES_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2)
     (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2)) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    EXISTS_TAC `ring_add r (ring_mul r u t) (ring_mul r v s):A` THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN RING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ring_module] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM PAIR] THEN
  MATCH_MP_TAC FIRST_MODULE_EPIMORPHISM_THEOREM THEN
  REWRITE_TAC[module_epimorphism; PAIR] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE];
    REWRITE_TAC[MODULE_HOMOMORPHISM_PAIRED; ETA_AX] THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULE_EPIMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC MODULE_EPIMORPHISM_RIGHT_COSET THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[prod_module; quotient_module; FST] THEN
  REWRITE_TAC[group_epimorphism; GROUP_HOMOMORPHISM_PAIRED; ETA_AX] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET] THEN
  ASM_SIMP_TAC[PROD_GROUP; QUOTIENT_GROUP; RING_ADDITIVE_GROUP] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`c:A->bool`; `d:A->bool`] THEN
  EQ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
   (X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  EXISTS_TAC
   `ring_add r (ring_mul r y (ring_mul r b v))
               (ring_mul r z (ring_mul r a u)):A` THEN
  SUBGOAL_THEN
   `ring_add r (ring_mul r y (ring_mul r b v))
               (ring_mul r z (ring_mul r a u)) IN ring_carrier (r:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`ring_additive_group r:A group`; `ideal_generated r {a:A}`; `y:A`;
      `ring_add r (ring_mul r y (ring_mul r b v))
                  (ring_mul r z (ring_mul r a u)):A`] RIGHT_COSET_EQ);
    MP_TAC(ISPECL
     [`ring_additive_group r:A group`; `ideal_generated r {b:A}`; `z:A`;
      `ring_add r (ring_mul r y (ring_mul r b v))
                  (ring_mul r z (ring_mul r a u)):A`] RIGHT_COSET_EQ)] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[group_div; RING_ADDITIVE_GROUP; ring_divides] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_NEG] THENL
   [EXISTS_TAC `ring_mul r u (ring_sub r y z):A`;
    EXISTS_TAC `ring_mul r v (ring_sub r z y):A`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN RING_TAC);;

let ISOMORPHIC_QUOTIENT_RING_MODULE_PRODUCT = prove
 (`!r (a:K->A) k.
        bezout_ring r /\ FINITE k /\
        (!i. i IN k ==> a i IN ring_carrier r) /\
        pairwise (\i j. ring_coprime r (a i,a j)) k
        ==> isomorphic_module r
             (quotient_module (ring_module r)
               (ideal_generated r {ring_product r k a}),
              sum_module k
               (\i. quotient_module (ring_module r)
                     (ideal_generated r {a i})))`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!c:A. module r (quotient_module (ring_module r) (ideal_generated r {c}))`
  ASSUME_TAC THENL
   [SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT DISCH_TAC THEN REWRITE_TAC[RING_PRODUCT_CLAUSES] THEN
    SUBGOAL_THEN
     `trivial_group
       (FST(quotient_module (ring_module r)
             (ideal_generated r {ring_1 r:A}))) /\
      trivial_group
       (FST(sum_module {}
             (\i:K. quotient_module (ring_module r)
                     (ideal_generated r {(a:K->A) i}))))`
    MP_TAC THENL
     [REWRITE_TAC[sum_module; quotient_module; FST_RING_MODULE;
                  TRIVIAL_SUM_GROUP; NOT_IN_EMPTY] THEN
      SUBGOAL_THEN `ideal_generated r {ring_1 r:A} = ring_carrier r`
      SUBST1_TAC THENL
       [SIMP_TAC[IDEAL_GENERATED_SING_EQ_CARRIER; RING_1; RING_UNIT_1];
        ALL_TAC] THEN
      MP_TAC(ISPEC `ring_additive_group (r:A ring)`
        TRIVIAL_QUOTIENT_GROUP_SELF) THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP];
      REWRITE_TAC[trivial_group] THEN STRIP_TAC] THEN
    REWRITE_TAC[isomorphic_module; module_isomorphism;
                module_isomorphisms] THEN
    MAP_EVERY EXISTS_TAC
     [`\x:A->bool.
         group_id(FST(sum_module {}
                       (\i:K. quotient_module (ring_module r)
                               (ideal_generated r {(a:K->A) i}))))`;
      `\y:K->A->bool.
         group_id(FST(quotient_module (ring_module r)
                       (ideal_generated r {ring_1 r:A})))`] THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ZERO; MODULE_SUM_MODULE; NOT_IN_EMPTY;
                 IN_SING];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `k:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT; PAIRWISE_INSERT] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module
     (quotient_module (ring_module r) (ideal_generated r {(a:K->A) i}))
     (quotient_module (ring_module r)
       (ideal_generated r {ring_product r k (a:K->A)}))` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `ring_coprime r ((a:K->A) i,ring_product r k a)` MP_TAC
    THENL
     [MATCH_MP_TAC BEZOUT_RING_COPRIME_PRODUCT THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
      ASM_MESON_TAC[ISOMORPHIC_QUOTIENT_RING_MODULE_COMAXIMAL;
                    BEZOUT_RING_COPRIME]];
    ALL_TAC] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module
     (quotient_module (ring_module r) (ideal_generated r {(a:K->A) i}))
     (sum_module k
       (\i. quotient_module (ring_module r) (ideal_generated r {a i})))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULES THEN
    ASM_SIMP_TAC[ISOMORPHIC_MODULE_REFL];
    ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
    MP_TAC(ISPECL [`r:A ring`; `i:K`; `k:K->bool`;
                   `\i:K. quotient_module (ring_module r)
                           (ideal_generated r {(a:K->A) i})`]
      ISOMORPHIC_SUM_MODULE_INSERT) THEN
    ASM_REWRITE_TAC[]]);;

let MODULE_COPRIME_KERNEL_TRIVIAL = prove
 (`!r G (e:A->B->B) a b x.
        bezout_ring r /\ module r (G,e) /\ ring_coprime r (a,b) /\
        x IN group_carrier G /\ e a x = group_id G /\ e b x = group_id G
        ==> x = group_id G`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `bezout_ring(r:A ring)` THEN
  ASM_SIMP_TAC[BEZOUT_RING_COPRIME] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC))))
   STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `x = (e:A->B->B) (ring_add r (ring_mul r a u) (ring_mul r b v)) x`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul r a u = ring_mul r u (a:A) /\
                ring_mul r b v = ring_mul r v (b:A)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL [ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
  MODULE_ASM_SIMP_TAC[RING_MUL; GROUP_MUL_LID; GROUP_ID]);;

(* Over a Bezout ring, for finitely many pairwise coprime q i: a sum of      *)
(* elements y i that the q i kill is zero only if every y i is, and every    *)
(* element that the product of the q i kills is such a sum                   *)
(* (MODULE_COPRIME_FAMILY_EXISTS).                                           *)
let MODULE_COPRIME_FAMILY_UNIQUE = prove
 (`!r G (e:A->B->B) k (q:K->A) y.
        bezout_ring r /\ module r (G,e) /\ FINITE k /\
        (!i. i IN k ==> q i IN ring_carrier r) /\
        (!i j. i IN k /\ j IN k /\ ~(i = j) ==> ring_coprime r (q i,q j)) /\
        (!i. i IN k
             ==> y i IN group_carrier G /\ e (q i) (y i) = group_id G) /\
        group_sum G k y = group_id G
        ==> !i. i IN k ==> y i = group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MATCH_MP_TAC MODULE_COPRIME_KERNEL_TRIVIAL THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `e:A->B->B`; `(q:K->A) i`;
    `ring_product r (k DELETE i) (q:K->A)`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BEZOUT_RING_COPRIME_PRODUCT THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN k /\ ~(j = i)
        ==> (e:A->B->B) (ring_product r (k DELETE i) (q:K->A)) ((y:K->B) j) =
            group_id G`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:K` THEN STRIP_TAC THEN
    SUBGOAL_THEN `k DELETE (i:K) = j INSERT ((k DELETE i) DELETE j)`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE] THEN
    MP_TAC(ISPECL [`r:A ring`; `(q:K->A) j`;
                   `ring_product r ((k DELETE i) DELETE j) (q:K->A)`]
      RING_MUL_SYM) THEN
    ASM_SIMP_TAC[RING_PRODUCT] THEN DISCH_THEN SUBST1_TAC THEN
    MODULE_ASM_SIMP_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `G:B group`;
                 `(e:A->B->B) (ring_product r (k DELETE i) (q:K->A))`;
                 `k:K->bool`; `y:K->B`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`; `e:A->B->B`] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN
    ASM_REWRITE_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[RING_PRODUCT] THEN
  SUBGOAL_THEN
   `group_sum G k ((e:A->B->B) (ring_product r (k DELETE i) (q:K->A)) o
                   (y:K->B)) =
    group_sum G {i} (e (ring_product r (k DELETE i) (q:K->A)) o y)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    ASM_SIMP_TAC[SING_SUBSET; IN_SING; o_THM];
    REWRITE_TAC[GROUP_SUM_SING; o_THM] THEN
    MODULE_ASM_SIMP_TAC[RING_PRODUCT]]);;

let MODULE_COPRIME_FAMILY_EXISTS = prove
 (`!r G (e:A->B->B) k (q:K->A).
        bezout_ring r /\ module r (G,e) /\ FINITE k /\
        (!i. i IN k ==> q i IN ring_carrier r) /\
        (!i j. i IN k /\ j IN k /\ ~(i = j) ==> ring_coprime r (q i,q j))
        ==> !x. x IN group_carrier G /\ e (ring_product r k q) x = group_id G
                ==> ?y. (!i. i IN k ==> y i IN group_carrier G /\
                                        e (q i) (y i) = group_id G) /\
                        group_sum G k y = x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  ONCE_REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`q:K->A`,`q:K->A`) THEN UNDISCH_TAC `FINITE(k:K->bool)` THEN
  SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; RING_PRODUCT_CLAUSES;
                GROUP_SUM_CLAUSES_EXISTS] THEN
    X_GEN_TAC `x:B` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:K`; `k:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `q:K->A` THEN REWRITE_TAC[FORALL_IN_INSERT; IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check
   (free_in `ring_product r (j INSERT k) (q:K->A)` o concl)) THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN DISCH_TAC THEN
  REMOVE_THEN "IH" (MP_TAC o SPEC `q:K->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "IH") THEN
  SUBGOAL_THEN `ring_coprime r ((q:K->A) j,ring_product r k q)` MP_TAC THENL
   [MATCH_MP_TAC BEZOUT_RING_COPRIME_PRODUCT THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[BEZOUT_RING_COPRIME; RING_PRODUCT]] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier r
        ==> (e:A->B->B) (ring_mul r ((q:K->A) j) (ring_product r k q))
                        (e c x) = group_id G /\
            e (ring_mul r (ring_product r k q) (q j)) (e c x) = group_id G`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul r (ring_product r k q) ((q:K->A) j) =
      ring_mul r (q j) (ring_product r k q)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[RING_PRODUCT];
      REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                   `ring_mul r ((q:K->A) j) (ring_product r k q)`;
                   `{group_id G:B}`] SUBMODULE_SMUL_PREIMAGE) THEN
    ASM_SIMP_TAC[SUBMODULE_TRIVIAL; RING_MUL; RING_PRODUCT] THEN
    REWRITE_TAC[submodule; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "IH" (MP_TAC o SPEC
   `(e:A->B->B) ((q:K->A) j) (e u x)`) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
      C MP (ASSUME `(u:A) IN ring_carrier r`) o SPEC `u:A`) THEN
    MODULE_ASM_SIMP_TAC[RING_PRODUCT; RING_MUL];
    DISCH_THEN(X_CHOOSE_THEN `z:K->B` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC
   `\i. if i = j then (e:A->B->B) (ring_product r k (q:K->A)) (e v x)
        else (z:K->B) i` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MODULE_ASM_SIMP_TAC[RING_PRODUCT];
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      C MP (ASSUME `(v:A) IN ring_carrier r`) o SPEC `v:A`) THEN
    MODULE_ASM_SIMP_TAC[RING_PRODUCT; RING_MUL];
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(i:K = j)` (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
    ABELIAN_GROUP_SUM_CLAUSES (lhand w))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT]; DISCH_THEN SUBST1_TAC] THEN
  MODULE_ASM_SIMP_TAC[RING_PRODUCT] THEN
  SUBGOAL_THEN
   `group_sum G k
     (\i. if i = j then (e:A->B->B) (ring_product r k (q:K->A)) (e v x)
          else (z:K->B) i) =
    group_sum G k z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(i:K = j)` (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `x = (e:A->B->B) (ring_add r (ring_mul r (ring_product r k (q:K->A)) v)
                               (ring_mul r (q j) u)) x`
  (fun th -> GEN_REWRITE_TAC RAND_CONV [th])
  THENL
   [SUBGOAL_THEN
     `ring_add r (ring_mul r (ring_product r k (q:K->A)) v)
                 (ring_mul r (q j) u) = ring_1 r`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[RING_ADD_SYM; RING_MUL; RING_PRODUCT];
      MODULE_ASM_SIMP_TAC[]];
    MODULE_ASM_SIMP_TAC[RING_MUL; RING_PRODUCT]]);;

(* ------------------------------------------------------------------------- *)
(* Linear independence and bases. A set is independent when a finite linear  *)
(* combination of its elements is zero only if all its coefficients are,     *)
(* which is the right notion over any ring; a basis is an independent set    *)
(* that spans the module. Monomorphisms carry independent sets to            *)
(* independent sets, isomorphisms carry bases to bases, and the standard     *)
(* basis of a free module is a basis.                                        *)
(* ------------------------------------------------------------------------- *)

let module_independent = new_definition
 `module_independent r (M:B group#(A->B->B)) s <=>
        s SUBSET group_carrier(FST M) /\
        !t c. FINITE t /\ t SUBSET s /\
              (!x. x IN t ==> c x IN ring_carrier r) /\
              group_sum (FST M) t (\x. SND M (c x) x) = group_id(FST M)
              ==> !x. x IN t ==> c x = ring_0 r`;;

let MODULE_INDEPENDENT_PAIR = prove
 (`!r G (e:A->B->B) s.
        module_independent r (G,e) s <=>
        s SUBSET group_carrier G /\
        !t c. FINITE t /\ t SUBSET s /\
              (!x. x IN t ==> c x IN ring_carrier r) /\
              group_sum G t (\x. e (c x) x) = group_id G
              ==> !x. x IN t ==> c x = ring_0 r`,
  REWRITE_TAC[module_independent]);;

let module_basis = new_definition
 `module_basis r (M:B group#(A->B->B)) s <=>
        module_independent r M s /\
        module_span r M s = group_carrier(FST M)`;;

let MODULE_BASIS_PAIR = prove
 (`!r G (e:A->B->B) s.
        module_basis r (G,e) s <=>
        module_independent r (G,e) s /\
        module_span r (G,e) s = group_carrier G`,
  REWRITE_TAC[module_basis]);;

let MODULE_INDEPENDENT_IMP_SUBSET = prove
 (`!r G (e:A->B->B) s.
        module_independent r (G,e) s ==> s SUBSET group_carrier G`,
  SIMP_TAC[module_independent]);;

let MODULE_BASIS_IMP_SUBSET = prove
 (`!r G (e:A->B->B) b.
        module_basis r (G,e) b ==> b SUBSET group_carrier G`,
  REWRITE_TAC[module_basis] THEN MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET]);;

let MODULE_INDEPENDENT_MONO = prove
 (`!r (M:B group#(A->B->B)) s t.
        module_independent r M s /\ t SUBSET s
        ==> module_independent r M t`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[module_independent] THEN MESON_TAC[SUBSET_TRANS]);;

let MODULE_INDEPENDENT_EMPTY = prove
 (`!r (M:B group#(A->B->B)). module_independent r M {}`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[module_independent; EMPTY_SUBSET; SUBSET_EMPTY] THEN
  MESON_TAC[NOT_IN_EMPTY]);;

let MODULE_INDEPENDENT_NONZERO = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M /\ ~trivial_ring r /\ module_independent r M s
        ==> ~(group_id(FST M) IN s)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`] THEN
  REWRITE_TAC[module_independent] THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`{group_id G:B}`; `\x:B. ring_1 r:A`]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL_ID) THEN
  ASM_SIMP_TAC[FINITE_SING; SING_SUBSET; IN_SING; FORALL_UNWIND_THM2;
               RING_1; GROUP_SUM_SING; GROUP_ID] THEN
  ASM_MESON_TAC[TRIVIAL_RING_10]);;

let MODULE_INDEPENDENT_NOT_IN_SPAN_DELETE = prove
 (`!r (M:B group#(A->B->B)) s x.
        module r M /\ ~trivial_ring r /\ module_independent r M s /\ x IN s
        ==> ~(x IN module_span r M (s DELETE x))`,
  REWRITE_TAC[FORALL_PAIR_THM; TRIVIAL_RING_10] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`;
                       `x:B`] THEN
  REWRITE_TAC[module_independent; FST; SND] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `s DELETE (x:B)`;
                 `x:B`] MODULE_SPAN_FINITARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~((x:B) IN t) /\ t SUBSET group_carrier (G:B group) /\
    (x:B) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:B->bool`]
                MODULE_SPAN_FREE_MODULE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> UNDISCH_TAC
   `(x:B) IN module_span (r:A ring) (G,(e:A->B->B)) t` THEN
   REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!y:B. y IN t ==> (c:B->A) y IN ring_carrier r`
  ASSUME_TAC THENL [ASM_MESON_TAC[FREE_MODULE_COORDINATE]; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o
    check ((=) `x:B` o lhand o concl)) THEN
  SUBGOAL_THEN
   `group_sum G t (\y:B. (e:A->B->B)
      (if y = x then ring_neg r (ring_1 r) else c y) y) = x`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->B->B) (ring_neg r (ring_1 r)) x = group_inv G x`
  ASSUME_TAC THENL
   [MODULE_ASM_SIMP_TAC[MODULE_NEG_SMUL; RING_1]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(x:B) INSERT t`;
    `\y:B. if y = x then ring_neg r (ring_1 r) else (c:B->A) y`] o
   check (is_forall o concl)) THEN
  REWRITE_TAC[NOT_IMP] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT];
    ASM SET_TAC[];
    REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SIMP_TAC[RING_NEG; RING_1] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_1];
    W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
      lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV];
    DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
    ASM_SIMP_TAC[IN_INSERT; RING_NEG_EQ_0; RING_1]]);;

let MODULE_INDEPENDENT_INSERT = prove
 (`!r G (e:A->B->B) c v.
        module r (G,e) /\ module_independent r (G,e) c /\
        v IN group_carrier G /\
        (!k m. k IN ring_carrier r /\ m IN module_span r (G,e) c /\
               ~(k = ring_0 r)
               ==> ~(group_mul G (e k v) m = group_id G))
        ==> module_independent r (G,e) (v INSERT c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
  GEN_REWRITE_TAC I [module_independent] THEN
  ASM_REWRITE_TAC[INSERT_SUBSET] THEN
  MAP_EVERY X_GEN_TAC [`u:B->bool`; `f:B->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y:B. y IN u ==> y IN group_carrier G` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`u SUBSET (v:B) INSERT c`; `(v:B) IN group_carrier G`;
      `(c:B->bool) SUBSET group_carrier G`] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(v:B) IN u` THENL
   [ALL_TAC;
    FIRST_ASSUM(MP_TAC o SPECL [`u:B->bool`; `f:B->A`] o CONJUNCT2 o
      GEN_REWRITE_RULE I [module_independent]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY UNDISCH_TAC [`u SUBSET (v:B) INSERT c`; `~((v:B) IN u)`] THEN
    SET_TAC[]] THEN
  MP_TAC(ISPECL [`G:B group`; `v:B`; `u DELETE (v:B)`;
                 `\y:B. (e:A->B->B) (f y) y`] ABELIAN_GROUP_SUM_CLAUSES) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_DELETE; INSERT_DELETE; IN_DELETE] THEN
  MODULE_ASM_SIMP_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `module_span r (G,(e:A->B->B)) c subgroup_of G` ASSUME_TAC
  THENL
   [MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum G (u DELETE v) (\y:B. (e:A->B->B) (f y) y) IN
    module_span r (G,e) c`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:B` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
                MATCH_MP MODULE_SPAN_CLOSED) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER] MODULE_SPAN_SUPERSET_GEN) THEN
    ASM_SIMP_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`u SUBSET (v:B) INSERT c`; `(y:B) IN u`; `~(y:B = v)`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->A) v = ring_0 r` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`(f:B->A) v`;
      `group_sum G (u DELETE v) (\y:B. (e:A->B->B) (f y) y)`] o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `v:B`)) (concl th) &&
                       can (find_term ((=) `group_id(G:B group)`))
                           (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN u DELETE v ==> (f:B->A) y = ring_0 r` ASSUME_TAC
  THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`u DELETE (v:B)`; `f:B->A`] o CONJUNCT2 o
      GEN_REWRITE_RULE I [module_independent]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN CONJ_TAC THENL
     [UNDISCH_TAC `u SUBSET (v:B) INSERT c` THEN SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `group_mul G ((e:A->B->B) (f v) v)
        (group_sum G (u DELETE v) (\y:B. e (f y) y)) = group_id G` THEN
    ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_SUM];
    ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  ASM_CASES_TAC `y:B = v` THEN ASM_SIMP_TAC[IN_DELETE]);;

let MODULE_INDEPENDENT_INSERT_IMP =
  let lemma = prove
   (`!r G (e:A->B->B) x t k m.
          module r (G,e) /\ FINITE t /\ ~(x IN t) /\
          module_independent r (G,e) (x INSERT t) /\
          k IN ring_carrier r /\ m IN module_span r (G,e) t /\
          group_mul G (e k x) m = group_id G
          ==> k = ring_0 r`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:B->bool`]
      MODULE_SPAN_FREE_MODULE_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> UNDISCH_TAC
      `(m:B) IN module_span r (G,(e:A->B->B)) t` THEN REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_IMAGE; CONJUNCT1 FREE_MODULE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`(x:B) INSERT t`; `\z:B. if z = (x:B) then (k:A) else (c:B->A) z`] o
     CONJUNCT2 o GEN_REWRITE_RULE I [module_independent]) THEN
    REWRITE_TAC[FINITE_INSERT; SUBSET_REFL; FORALL_IN_INSERT] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p ==> (p ==> q /\ r) ==> q`) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(z:B = x)` (fun th -> ASM_SIMP_TAC[th]) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:B group`; `x:B`; `t:B->bool`;
                   `\z:B. (e:A->B->B)
                         (if z = (x:B) then (k:A) else (c:B->A) z) z`]
      ABELIAN_GROUP_SUM_CLAUSES) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN MODULE_ASM_SIMP_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `group_sum G t
       (\x':B. (e:A->B->B) (if x' = x then (k:A) else (c:B->A) x') x') = m`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(z:B = x)` (fun th -> REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[];
      FIRST_ASSUM ACCEPT_TAC]) in
  prove
   (`!r G (e:A->B->B) x t k m.
          module r (G,e) /\ ~(x IN t) /\
          module_independent r (G,e) (x INSERT t) /\
          k IN ring_carrier r /\ m IN module_span r (G,e) t /\
          group_mul G (e k x) m = group_id G
          ==> k = ring_0 r`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `t:B->bool`; `m:B`]
      MODULE_SPAN_FINITARY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC lemma THEN
    MAP_EVERY EXISTS_TAC
     [`G:B group`; `e:A->B->B`; `x:B`; `u:B->bool`; `m:B`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_INDEPENDENT_MONO THEN
    EXISTS_TAC `(x:B) INSERT t` THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

let MODULE_INDEPENDENT_UNION = prove
 (`!r G (e:A->B->B) s t.
        module r (G,e) /\ module_independent r (G,e) s /\
        module_independent r (G,e) t /\
        module_span r (G,e) s INTER module_span r (G,e) t = {group_id G}
        ==> module_independent r (G,e) (s UNION t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `(s:B->bool) SUBSET group_carrier G /\ (t:B->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `module_span r (G,e:A->B->B) s`] SUBMODULE_CLOSED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `module_span r (G,e:A->B->B) t`] SUBMODULE_CLOSED) THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:B. x IN s ==> x IN module_span r (G,e:A->B->B) s) /\
    (!x:B. x IN t ==> x IN module_span r (G,e:A->B->B) t)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_SPAN_SUPERSET; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[module_independent; UNION_SUBSET] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`k:B->bool`; `c:B->A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (SET_RULE
   `k SUBSET s UNION t ==> !x:B. x IN k /\ ~(x IN s) ==> x IN t`)) THEN
  SUBGOAL_THEN `!x:B. x IN k ==> x IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(k:B->bool) SUBSET s UNION t` THEN
    UNDISCH_TAC `(s:B->bool) SUBSET group_carrier G` THEN
    UNDISCH_TAC `(t:B->bool) SUBSET group_carrier G` THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `x1 = group_sum G (k INTER s) (\x:B. (e:A->B->B) (c x) x)` THEN
  ABBREV_TAC `x2 = group_sum G (k DIFF s) (\x:B. (e:A->B->B) (c x) x)` THEN
  SUBGOAL_THEN `group_mul G x1 x2 = group_id(G:B group)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x1"; "x2"] THEN
    REWRITE_TAC[SET_RULE `k INTER s = {x:B | x IN k /\ x IN s}`;
                SET_RULE `k DIFF s = {x:B | x IN k /\ ~(x IN s)}`] THEN
    REWRITE_TAC[GROUP_SUM_RESTRICT_SET] THEN
    W(MP_TAC o PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_MUL o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_ID] THEN MODULE_ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    TRANS_TAC EQ_TRANS `group_sum G k (\x:B. (e:A->B->B) (c x) x)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MODULE_ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x1 IN module_span r (G,e:A->B->B) s /\
    x2 IN module_span r (G,e:A->B->B) t`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x1"; "x2"] THEN CONJ_TAC THEN
    MATCH_MP_TAC IN_SUBGROUP_SUM THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
       MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN
       ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
       ALL_TAC]) THEN
    REWRITE_TAC[IN_INTER; IN_DIFF] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `x1 = group_id(G:B group) /\ x2 = group_id G`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `x1 IN module_span r (G,e:A->B->B) t` ASSUME_TAC THENL
     [SUBGOAL_THEN `x1:B = group_inv G x2` SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[GROUP_RINV_EQ]; ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `x1:B = group_id G` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP (SET_RULE
       `s INTER t = {a} ==> !x:B. x IN s /\ x IN t ==> x = a`)) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `group_mul G x1 x2 = group_id(G:B group)` THEN
    ASM_SIMP_TAC[GROUP_MUL_LID];
    ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN ASM_CASES_TAC `(y:B) IN s` THENL
   [MP_TAC(SPECL [`k INTER s:B->bool`; `c:B->A`] (CONJUNCT2(GEN_REWRITE_RULE I
      [module_independent] (ASSUME `module_independent r (G,e:A->B->B) s`))));
    MP_TAC(SPECL [`k DIFF s:B->bool`; `c:B->A`] (CONJUNCT2(GEN_REWRITE_RULE I
      [module_independent] (ASSUME `module_independent r (G,e:A->B->B) t`))))]
  THEN ASM_SIMP_TAC[FINITE_INTER; FINITE_DIFF; INTER_SUBSET; IN_INTER; IN_DIFF;
                    SUBSET]);;

(* The image of an injective family f on k is independent if the sum over k  *)
(* of the c i times f i is zero only when every c i is.                      *)
let MODULE_INDEPENDENT_IMAGE_INJECTIVE = prove
 (`!r G (e:A->B->B) k (f:K->B).
        module r (G,e) /\
        (!i. i IN k ==> f i IN group_carrier G) /\
        (!i j. i IN k /\ j IN k /\ f i = f j ==> i = j) /\
        (!c. (!i. i IN k ==> c i IN ring_carrier r) /\
             group_sum G k (\i. e (c i) (f i)) = group_id G
             ==> !i. i IN k ==> c i = ring_0 r)
        ==> module_independent r (G,e) (IMAGE f k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "INJ") (LABEL_TAC "FI")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  REWRITE_TAC[module_independent] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`tt:B->bool`; `c:B->A`] THEN STRIP_TAC THEN
  ABBREV_TAC `zz = {i | i IN k /\ (f:K->B) i IN tt}` THEN
  SUBGOAL_THEN `IMAGE (f:K->B) zz = tt` ASSUME_TAC THENL
   [EXPAND_TAC "zz" THEN ASM SET_TAC[]; ALL_TAC] THEN
  USE_THEN "FI" (MP_TAC o SPEC
   `\i:K. if (f:K->B) i IN tt then (c:B->A) (f i) else ring_0 r`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
      ALL_TAC] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o check
     (fun th -> is_eq(concl th) && rhs(concl th) = `group_id (G:B group)` &&
                can (find_term ((=) `tt:B->bool`)) (lhs(concl th)))) THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) o
      check (fun th -> concl th = `IMAGE (f:K->B) zz = tt`)) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "zz" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `group_sum G zz (\i:K. (e:A->B->B)
        (if (f:K->B) i IN tt then (c:B->A) (f i) else ring_0 r) (f i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN CONJ_TAC THENL
       [EXPAND_TAC "zz" THEN SET_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `i:K` THEN EXPAND_TAC "zz" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~((f:K->B) i IN tt)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_0_SMUL th]);
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN
      EXPAND_TAC "zz" THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?i:K. i IN zz /\ x = (f:K->B) i` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `(i:K) IN zz` THEN EXPAND_TAC "zz" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `ring_0 (r:A ring)`)) (concl th) &&
    can (find_term ((=) `tt:B->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[]);;

(* Over an integral domain, a finite set g has an independent subset s such  *)
(* that one nonzero scalar d takes the span of g into the span of s.         *)
let MODULE_SPAN_INDEPENDENT_MULTIPLE = prove
 (`!r G (e:A->B->B) g.
        integral_domain r /\ module r (G,e) /\ FINITE g /\
        g SUBSET group_carrier G
        ==> ?s d. s SUBSET g /\ module_independent r (G,e) s /\
                  d IN ring_carrier r /\ ~(d = ring_0 r) /\
                  !x. x IN module_span r (G,e) g
                      ==> e d x IN module_span r (G,e) s`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`{}:B->bool`; `ring_1 r:A`] THEN
    REWRITE_TAC[EMPTY_SUBSET; MODULE_INDEPENDENT_EMPTY; RING_1] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[integral_domain]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:B`; `g:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
  REMOVE_THEN "IH"
   (MP_TAC o C MP (ASSUME `(g:B->bool) SUBSET group_carrier G`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` (X_CHOOSE_THEN `d:A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!z:B. z IN g ==> z IN module_span r (G,(e:A->B->B)) g`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER] MODULE_SPAN_SUPERSET_GEN) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g:B->bool) SUBSET group_carrier G` THEN
    UNDISCH_TAC `(z:B) IN g` THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `module_independent r (G,(e:A->B->B)) (y INSERT s)` THENL
   [MAP_EVERY EXISTS_TAC [`(y:B) INSERT s`; `d:A`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(s:B->bool) SUBSET g` THEN SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `module_span r (G,e) (y INSERT g) SUBSET
      {w | w IN group_carrier G /\
           (e:A->B->B) d w IN module_span r (G,e) (y INSERT s)}`
    MP_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBMODULE_SMUL_PREIMAGE THEN
        ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_INSERT; IN_ELIM_THM] THEN
      X_GEN_TAC `z:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
       [FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
                    MATCH_MP MODULE_SPAN_CLOSED) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER]
          MODULE_SPAN_SUPERSET_GEN) THEN
        ASM_REWRITE_TAC[IN_INSERT];
        SUBGOAL_THEN `module_span r (G,e) s SUBSET
                      module_span r (G,(e:A->B->B)) (y INSERT s)`
        MP_TAC THENL [MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[];
                      ALL_TAC] THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`; `y:B`]
    MODULE_INDEPENDENT_INSERT) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:A` (X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(e:A->B->B) k y IN module_span r (G,e) s` ASSUME_TAC THENL
   [SUBGOAL_THEN `(m:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `group_inv G m = (e:A->B->B) k y` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC GROUP_RINV_UNIQUE THEN MODULE_ASM_SIMP_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o el 2 o CONJUNCTS o
                  MATCH_MP MODULE_SPAN_CLOSED) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`s:B->bool`; `ring_mul r d k:A`] THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN CONJ_TAC THENL
   [UNDISCH_TAC `(s:B->bool) SUBSET g` THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G,e) (y INSERT g) SUBSET
    {w | w IN group_carrier G /\
         (e:A->B->B) (ring_mul r d k) w IN module_span r (G,e) s}`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_SMUL_PREIMAGE THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN; RING_MUL];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_INSERT; IN_ELIM_THM] THEN
    X_GEN_TAC `z:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [MODULE_ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
                  MATCH_MP MODULE_SPAN_CLOSED) THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `ring_mul r d k = ring_mul r k (d:A)` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MODULE_ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
                  MATCH_MP MODULE_SPAN_CLOSED) THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]]);;

let MODULE_INDEPENDENT_INJECTIVE_PREIMAGE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f s.
        module r (G,e) /\
        module_homomorphism r ((G,e),(G',e')) f /\
        s SUBSET group_carrier G /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
        module_independent r (G',e') (IMAGE f s)
        ==> module_independent r (G,e) s`,
  let lemma = prove
     (`!r G (e:A->B->B) G' (e':A->C->C) f s.
          module r (G,e) /\ module r (G',e') /\
          module_homomorphism r ((G,e),(G',e')) f /\
          s SUBSET group_carrier G /\
          (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
          module_independent r (G',e') (IMAGE f s)
          ==> module_independent r (G,e) s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
    ONCE_REWRITE_TAC[TAUT `p /\ q /\ r ==> s <=> p /\ q /\ ~s ==> ~r`] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
     [module_independent]) THEN
    ASM_REWRITE_TAC[module_independent] THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x:B. x IN t ==> x IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN t ==> (@z. z IN t /\ (f:B->C) z = f x) = x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
      ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `abelian_group(G:B group) /\ abelian_group(G':C group)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
    MP_TAC(ISPECL [`G':C group`; `f:B->C`;
                   `\y. (e':A->C->C) ((c:B->A) (@z. z IN t /\ f z = y)) y`;
                   `t:B->bool`] GROUP_SUM_IMAGE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`IMAGE (f:B->C) t`; `\y. (c:B->A) (@z. z IN t /\ (f:B->C) z = y)`]) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `group_sum G' t ((f:B->C) o (\x. (e:A->B->B) (c x) x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[o_THM] THEN
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:B group`; `G':C group`; `f:B->C`; `t:B->bool`;
                   `\x. (e:A->B->B) (c x) x`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    MODULE_ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[]) in
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `h = group_image (G:B group,G':C group) f` THEN
  SUBGOAL_THEN `submodule r (G':C group,e':A->C->C) h` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN MATCH_MP_TAC SUBMODULE_GROUP_IMAGE THEN
    EXISTS_TAC `e:A->B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SUBMODULE_PAIR]) THEN
  MATCH_MP_TAC lemma THEN
  MAP_EVERY EXISTS_TAC
   [`subgroup_generated G' (h:C->bool)`; `e':A->C->C`; `f:B->C`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`r:A ring`;
      `quotient_module (G:B group,e:A->B->B) (group_kernel (G,G') (f:B->C))`]
     MODULE_ISOMORPHIC_IMAGE) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBMODULE_GROUP_KERNEL THEN
      EXISTS_TAC `e':A->C->C` THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "h" THEN MATCH_MP_TAC FIRST_MODULE_ISOMORPHISM_THEOREM THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL
     [`r:A ring`; `(G:B group,e:A->B->B)`; `(G':C group,e':A->C->C)`;
      `h:C->bool`; `f:B->C`] MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    ASM_REWRITE_TAC[module_on] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXPAND_TAC "h" THEN REWRITE_TAC[group_image; SUBSET_REFL];
    UNDISCH_TAC
     `module_independent r (G':C group,e':A->C->C) (IMAGE (f:B->C) s)` THEN
    REWRITE_TAC[MODULE_INDEPENDENT_PAIR; CONJUNCT2 SUBGROUP_GENERATED] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC
     [MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `IMAGE (f:B->C) s SUBSET h` ASSUME_TAC THENL
     [EXPAND_TAC "h" THEN REWRITE_TAC[group_image] THEN
      MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MAP_EVERY X_GEN_TAC [`t:C->bool`; `c:C->A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_SUM_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[SUBSET]]);;

let MODULE_INDEPENDENT_SUBGROUP_GENERATED = prove
 (`!r G (e:A->B->B) s b.
        submodule r (G,e) s /\ b SUBSET s
        ==> (module_independent r (subgroup_generated G s,e) b <=>
             module_independent r (G,e) b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [SUBMODULE_PAIR]) THEN
  ASM_SIMP_TAC[MODULE_INDEPENDENT_PAIR; CONJUNCT2 SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET group_carrier G`
   (fun th -> REWRITE_TAC[th]) THENL [ASM SET_TAC[]; ALL_TAC] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `(t:B->bool) SUBSET b` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `!x:B. x IN t ==> (c:B->A) x IN ring_carrier r` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:B group`; `s:B->bool`; `t:B->bool`;
                 `\x:B. (e:A->B->B) (c x) x`]
    GROUP_SUM_SUBGROUP_GENERATED) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let MODULE_INDEPENDENT_MONOMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f b.
        module r M /\ module_monomorphism r (M,N) f /\
        module_independent r M b
        ==> module_independent r N (IMAGE f b)`,
  let lemma = prove
   (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f b.
          module r M /\ module_isomorphism r (M,N) f /\
          module_independent r M b
          ==> module_independent r N (IMAGE f b)`,
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
      `f:B->C`; `b:B->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `module r (H:C group,e':A->C->C)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE;
                    MODULE_ISOMORPHISM_IMP_EPIMORPHISM];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                   `e':A->C->C`; `f:B->C`]
      MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:C->B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`;
                   `(H:C group,(e':A->C->C))`; `f:B->C`]
      MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM; FST] THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `H:C group`; `e':A->C->C`; `G:B group`;
                         `e:A->B->B`; `g:C->B`; `IMAGE (f:B->C) b`]
       MODULE_INDEPENDENT_INJECTIVE_PREIMAGE) THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    SUBGOAL_THEN `IMAGE (g:C->B) (IMAGE f b) = b` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `IMAGE (\x:B. x) b` THEN CONJ_TAC THENL
       [MATCH_MP_TAC IMAGE_EQ THEN REWRITE_TAC[o_THM] THEN ASM SET_TAC[];
        REWRITE_TAC[IMAGE_ID]];
      ASM_REWRITE_TAC[FORALL_IN_IMAGE_2] THEN ASM SET_TAC[]]) in
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                       `e':A->C->C`; `f:B->C`; `b:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `submodule r (G',e':A->C->C) (IMAGE (f:B->C) (group_carrier G))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `(G:B group,e:A->B->B)` THEN
    ASM_SIMP_TAC[SUBMODULE_CARRIER] THEN
    ASM_MESON_TAC[MODULE_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G':C group`; `e':A->C->C`;
                 `IMAGE (f:B->C) (group_carrier G)`; `IMAGE (f:B->C) b`]
    MODULE_INDEPENDENT_SUBGROUP_GENERATED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_SUBSET THEN
    ASM_MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
    `(subgroup_generated G' (IMAGE (f:B->C) (group_carrier G)),e':A->C->C)`;
    `f:B->C`; `b:B->bool`] lemma) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `(G':C group,e':A->C->C)`; `f:B->C`]
    (REWRITE_RULE[module_on] MODULE_ISOMORPHISM_ONTO_IMAGE)) THEN
  ASM_REWRITE_TAC[FST; SND; group_image]);;

let MODULE_INDEPENDENT_FREE_MODULE_BASIS = prove
 (`!(r:A ring) (k:K->bool).
        module_independent r (free_module r k)
                           (IMAGE (free_module_basis r k) k)`,
  REPEAT GEN_TAC THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE_ALT] (ISPECL [`r:A ring`; `k:K->bool`]
         MODULE_FREE_MODULE)) THEN
  MP_TAC(REWRITE_RULE[FREE_MODULE_ALT] (ISPECL [`r:A ring`; `k:K->bool`]
         FREE_MODULE_BASIS_IN_FREE_MODULE)) THEN
  REWRITE_TAC[FREE_MODULE_ALT; module_independent] THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:(K->A)->bool`; `c:(K->A)->A`] THEN STRIP_TAC THEN
  X_GEN_TAC `y:K->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?j:K. j IN k /\ y = free_module_basis (r:A ring) k j`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `group_sum (sum_group k (\i:K. ring_additive_group (r:A ring))) t
      (\x:K->A. RESTRICTION k (\i. ring_mul r (c x) (x i))) =
    group_id (sum_group k (\i. ring_additive_group r))` THEN
  DISCH_THEN(MP_TAC o AP_TERM `\z:K->A. z j`) THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`sum_group k (\i:K. ring_additive_group(r:A ring))`;
                 `ring_additive_group(r:A ring)`; `\z:K->A. z j`;
                 `t:(K->A)->bool`;
                 `\x:K->A. RESTRICTION k
                             (\i:K. ring_mul (r:A ring) (c x) (x i))`]
                GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ABELIAN_SUM_GROUP; ABELIAN_RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_SUM_PROJECTION; FINITE_RESTRICT] THEN
    X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o BETA_RULE o
      SPECL [`(c:(K->A)->A) x`; `x:K->A`] o MATCH_MP MODULE_SMUL) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  REWRITE_TAC[o_DEF; SUM_GROUP_CLAUSES] THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN
   `group_sum (ring_additive_group r) t
      (\x:K->A. ring_mul (r:A ring) (c x) (x j)) =
    group_sum (ring_additive_group r) {free_module_basis r k j}
      (\x:K->A. ring_mul (r:A ring) (c x) (x j))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:K->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?i:K. i IN k /\ x = free_module_basis (r:A ring) k i`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(j:K = i)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:K->A) j = ring_0 r` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[free_module_basis; RESTRICTION]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADDITIVE_GROUP; RING_MUL_RZERO] THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_SUM_SING; RING_ADDITIVE_GROUP] THEN
  SUBGOAL_THEN `(c:(K->A)->A) (free_module_basis r k j) IN ring_carrier r`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `free_module_basis (r:A ring) (k:K->bool) j j = ring_1 r`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[free_module_basis; RESTRICTION];
    ASM_SIMP_TAC[RING_MUL_RID]]);;

let MODULE_BASIS_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool).
        module_basis r (free_module r k) (IMAGE (free_module_basis r k) k)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`]
         MODULE_INDEPENDENT_FREE_MODULE_BASIS) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_SPAN_FREE_MODULE_BASIS) THEN
  REWRITE_TAC[FREE_MODULE_ALT; module_basis] THEN SIMP_TAC[]);;

let MODULE_BASIS_TRIVIAL_RING = prove
 (`!(r:A ring) (M:B group#(A->B->B)) x.
        module r M /\ trivial_ring r /\ x IN group_carrier(FST M)
        ==> module_basis r M {x}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
    MODULE_TRIVIAL_RING_CARRIER) THEN
  ASM_REWRITE_TAC[FST; trivial_group] THEN DISCH_TAC THEN
  REWRITE_TAC[module_basis; module_independent] THEN REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    UNDISCH_TAC `trivial_ring(r:A ring)` THEN REWRITE_TAC[trivial_ring] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; IN_SING]) THEN MESON_TAC[];
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[MODULE_SPAN_SUBSET];
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `{x:B}` THEN CONJ_TAC THENL
       [ASM SET_TAC[];
        MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM SET_TAC[]]]]);;

let MODULE_BASIS_SUBMODULE = prove
 (`!r V (e:A->B->B) u b.
        module r (V,e) /\ submodule r (V,e) u
        ==> (module_basis r (subgroup_generated V u,e) b <=>
             b SUBSET u /\ module_independent r (V,e) b /\
             module_span r (V,e) b = u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  REWRITE_TAC[module_basis] THEN
  ASM_CASES_TAC `(b:B->bool) SUBSET u` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[module_independent] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]] THEN
  ASM_SIMP_TAC[MODULE_SPAN_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET group_carrier V` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `u:B->bool`]
    SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t (c:B->A). FINITE t /\ t SUBSET b /\
                 (!x. x IN t ==> c x IN ring_carrier r)
                 ==> group_sum (subgroup_generated V u) t
                       (\x. (e:A->B->B) (c x) x) =
                     group_sum V t (\x. e (c x) x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_SUM_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `e:A->B->B`)) (concl th) &&
      can (find_term ((=) `u:B->bool`)) (concl th) &&
      not (can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "group_sum")) (concl th)))) THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[module_independent; CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED)] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  EQ_TAC THEN DISCH_THEN(fun ind ->
    MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->A`] THEN
    STRIP_TAC THEN POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC ind THEN ASM_SIMP_TAC[]));;

let MODULE_BASIS_UNION_COMPLEMENT = prove
 (`!r V (e:A->B->B) u w bu bw.
        module r (V,e) /\ submodule r (V,e) u /\ submodule r (V,e) w /\
        u INTER w = {group_id V} /\ group_setmul V u w = group_carrier V /\
        module_basis r (subgroup_generated V u,e) bu /\
        module_basis r (subgroup_generated V w,e) bw
        ==> module_basis r (V,e) (bu UNION bw)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `u:B->bool`;
                 `bu:B->bool`] MODULE_BASIS_SUBMODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `V:B group`; `e:A->B->B`; `w:B->bool`;
                 `bw:B->bool`] MODULE_BASIS_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_basis] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_INDEPENDENT_UNION THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[MODULE_SPAN_UNION]]);;

(* A basis c of the target of an epimorphism f lifts to an independent set b *)
(* that f maps bijectively onto c, and f maps the span of b onto the target. *)
let MODULE_EPIMORPHISM_LIFT_BASIS = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f c.
        module r (G,e) /\
        module_epimorphism r ((G,e),(G',e')) f /\
        module_basis r (G',e') c
        ==> ?b. b SUBSET group_carrier G /\ IMAGE f b = c /\
                (!x y. x IN b /\ y IN b /\ f x = f y ==> x = y) /\
                module_independent r (G,e) b /\
                IMAGE f (module_span r (G,e) b) = group_carrier G'`,
  REWRITE_TAC[MODULE_EPIMORPHISM_SURJECTIVE; module_basis] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
  SUBGOAL_THEN `!y. y IN c ==> ?x. x IN group_carrier G /\ (f:B->C) x = y`
  MP_TAC THENL
   [UNDISCH_TAC `IMAGE (f:B->C) (group_carrier G) = group_carrier G'` THEN
    UNDISCH_TAC `(c:C->bool) SUBSET group_carrier G'` THEN SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `p:C->B` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN `IMAGE (p:C->B) c SUBSET group_carrier G /\
                IMAGE (f:B->C) (IMAGE p c) = c`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (is_forall o concl)) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN IMAGE (p:C->B) c /\ y IN IMAGE p c /\ (f:B->C) x = f y
          ==> x = y`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (is_forall o concl)) THEN SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (p:C->B) c` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_INDEPENDENT_INJECTIVE_PREIMAGE THEN
    MAP_EVERY EXISTS_TAC [`G':C group`; `e':A->C->C`; `f:B->C`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                   `e':A->C->C`; `f:B->C`; `IMAGE (p:C->B) c`]
      MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[]]);;

let MODULE_BASIS_ISOMORPHIC_IMAGE_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f b.
        module r M /\ module_isomorphism r (M,N) f /\ module_basis r M b
        ==> module_basis r N (IMAGE f b)`,
  REWRITE_TAC[module_basis] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MODULE_INDEPENDENT_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `M:B group#(A->B->B)` THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_MONOMORPHISM];
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [module_independent]) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
      `f:B->C`; `b:B->bool`] MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN) THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM) THEN
    SIMP_TAC[GROUP_ISOMORPHISM]]);;

let MODULE_BASIS_ISOMORPHIC_IMAGE = prove
 (`!r G (e:A->B->B) G' (e':A->C->C) f b.
        module r (G,e) /\
        module_isomorphism r ((G,e),(G',e')) f /\ module_basis r (G,e) b
        ==> module_basis r (G',e') (IMAGE f b)`,
  MESON_TAC[MODULE_BASIS_ISOMORPHIC_IMAGE_GEN]);;

(* ------------------------------------------------------------------------- *)
(* A module with a basis is free: an independent set b gives an isomorphism  *)
(* of free_module r b onto its span, and onto M when b is a basis. So every  *)
(* element has unique coordinates in a basis, and a homomorphism can be      *)
(* prescribed arbitrarily on a basis.                                        *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_FREE_MODULE_SPAN = prove
 (`!r G (e:A->B->B) b.
        module r (G,e) /\ module_independent r (G,e) b
        ==> module_isomorphism r
             (free_module r b,
              (subgroup_generated G (module_span r (G,e) b),e))
             (\c. group_sum G b (\x. e (c x) x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
  SUBGOAL_THEN `module_span r (G,(e:A->B->B)) b subgroup_of G`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_MODULE_SPAN; SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_SPAN_FREE_MODULE_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `G:B group`; `e:A->B->B`;
                 `\x:B. x`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP MODULE_ISOMORPHISM_GROUP_ISOMORPHISM
               (SPEC_ALL MODULE_FREE_MODULE)] THEN
  REWRITE_TAC[FREE_MODULE_ALT; module_homomorphism] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ; GROUP_ISOMORPHISM;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  STRIP_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  MP_TAC(ISPECL [`sum_group b (\i:B. ring_additive_group(r:A ring))`;
                 `G:B group`; `\c. group_sum G b (\x. (e:A->B->B) (c x) x)`]
    GROUP_MONOMORPHISM_ALT) THEN
  ASM_REWRITE_TAC[group_monomorphism] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP; IN_CARTESIAN_PRODUCT;
              IN_ELIM_THM] THEN
  X_GEN_TAC `c:B->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:B. x IN b ==> (c:B->A) x = ring_0 r` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      SPECL [`{x:B | x IN b /\ ~((c:B->A) x = ring_0 r)}`; `c:B->A`] o
      CONJUNCT2 o GEN_REWRITE_RULE I [MODULE_INDEPENDENT_PAIR]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET_RESTRICT] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `group_sum G b (\x. (e:A->B->B) (c x) x)` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET_RESTRICT; IN_ELIM_THM] THEN
      X_GEN_TAC `x:B` THEN
      ASM_CASES_TAC `(x:B) IN b` THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_0_SMUL) THEN ASM SET_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]];
    CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[RESTRICTION_UNIQUE]]);;

let ISOMORPHIC_MODULE_FREE_MODULE_BASIS = prove
 (`!r (M:B group#(A->B->B)) b.
        module r M /\ module_basis r M b
        ==> isomorphic_module r (free_module r b,M)`,
  REWRITE_TAC[FORALL_PAIR_THM; module_basis] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  MESON_TAC[MODULE_ISOMORPHISM_IMP_ISOMORPHIC]);;

let MODULE_ISOMORPHISM_FREE_MODULE_BASIS = prove
 (`!r (M:B group#(A->B->B)) b.
        module r M /\ module_basis r M b
        ==> module_isomorphism r (free_module r b,M)
             (\c. group_sum (FST M) b (\x. SND M (c x) x))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; module_basis] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER]);;

let MODULE_ISOMORPHISM_FREE_MODULE_INDEXED_BASIS = prove
 (`!r (M:B group#(A->B->B)) (k:K->bool) (e:K->B).
        module r M /\
        (!i j. i IN k /\ j IN k /\ e i = e j ==> i = j) /\
        module_basis r M (IMAGE e k)
        ==> module_isomorphism r (free_module r k,M)
             (\c. group_sum (FST M) k (\i. SND M (c i) (e i)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `sm:A->B->B`; `k:K->bool`; `e:K->B`] THEN
  REWRITE_TAC[module_basis; module_independent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ind")) ASSUME_TAC))) THEN
  REMOVE_THEN "inj"
   (MP_TAC o GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE]) THEN
  DISCH_THEN(X_CHOOSE_TAC `ginv:B->K`) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,sm:A->B->B)`; `k:K->bool`;
                 `e:K->B`] MODULE_ISOMORPHISM_FREE_MODULE_SUM) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `IMAGE (e:K->B) k SUBSET group_carrier(G:B group)` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  X_GEN_TAC `x:K->A` THEN STRIP_TAC THEN
  ABBREV_TAC `l = {i:K | i IN k /\ ~((x:K->A) i = ring_0 r)}` THEN
  SUBGOAL_THEN `(l:K->bool) SUBSET k` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN REWRITE_TAC[SUBSET_RESTRICT]; ALL_TAC] THEN
  REMOVE_THEN "ind" (MP_TAC o SPECL
   [`IMAGE (e:K->B) l`; `(x:K->A) o (ginv:B->K)`]) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_SUBSET; FORALL_IN_IMAGE; o_THM] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:B group`; `e:K->B`;
                   `\y:B. (sm:A->B->B) ((x:K->A) ((ginv:B->K) y)) y`;
                   `l:K->bool`] GROUP_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ASM SET_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    TRANS_TAC EQ_TRANS
     `group_sum G l (\i:K. (sm:A->B->B) (x i) (e i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[o_THM] THEN ASM SET_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "l" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:K` THEN
      ASM_CASES_TAC `(i:K) IN k` THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_0_SMUL) THEN
      ASM SET_TAC[]];
    EXPAND_TAC "l" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let MODULE_BASIS_SING_ISOMORPHISM = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) x.
        module r (G,e) /\ module_basis r (G,e) {x}
        ==> module_isomorphism r (ring_module r,(G,e)) (\a. e a x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_basis; module_independent] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `x:B`]
        MODULE_HOMOMORPHISM_RING_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM; MODULE_RING_MODULE;
               GROUP_ISOMORPHISM] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [module_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_MODULE; RING_ADDITIVE_GROUP] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`]
          MODULE_SPAN_SING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SIMPLE_IMAGE];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`{x:B}`; `\y:B. ring_sub r a b:A`]) THEN
    ASM_SIMP_TAC[FINITE_SING; SUBSET_REFL; IN_SING; FORALL_UNWIND_THM2;
                 RING_SUB; GROUP_SUM_SING] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th;
                                       MATCH_MP MODULE_SMUL th; RING_SUB]) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th;
                                       GROUP_DIV_REFL; RING_SUB_EQ_0])]);;

(* Every element of a module with a basis b is the sum of c y times y over b *)
(* for exactly one family c of scalars with finite support.                  *)
let MODULE_BASIS_EXPANSION_UNIQUE = prove
 (`!r (M:B group#(A->B->B)) b x.
        module r M /\ module_basis r M b /\ x IN group_carrier(FST M)
        ==> ?!c. c IN group_carrier(FST(free_module r b)) /\
                 group_sum (FST M) b (\y. SND M (c y) y) = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
        MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ASM_MESON_TAC[]]);;

let MODULE_BASIS_COORDINATES = prove
 (`!r (M:B group#(A->B->B)) b x.
        module r M /\ module_basis r M b /\ x IN group_carrier(FST M)
        ==> ?c. (!y. y IN b ==> c y IN ring_carrier r) /\
                x = group_sum (FST M) b (\y. SND M (c y) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_EXPANSION_UNIQUE) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM; CONJUNCT1 FREE_MODULE;
              IN_ELIM_THM] THEN
  MESON_TAC[]);;

let MODULE_BASIS_COORDINATES_UNIQUE = prove
 (`!r (M:B group#(A->B->B)) b c d.
        module r M /\ FINITE b /\ module_basis r M b /\
        (!y. y IN b ==> c y IN ring_carrier r /\ d y IN ring_carrier r) /\
        group_sum (FST M) b (\y. SND M (c y) y) =
        group_sum (FST M) b (\y. SND M (d y) y)
        ==> !y. y IN b ==> c y = d y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM;
                  MATCH_MP MODULE_ISOMORPHISM_GROUP_ISOMORPHISM
                   (SPEC_ALL MODULE_FREE_MODULE)] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`RESTRICTION b (c:B->A)`; `RESTRICTION b (d:B->A)`] o
   CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[CONJUNCT1 FREE_MODULE; IN_ELIM_THM;
              RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `b:B->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ASM_SIMP_TAC[RESTRICTION];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `b:B->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST M) b (\y. SND (M:B group#(A->B->B)) (c y) y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (FST M) b (\y. SND (M:B group#(A->B->B)) (d y) y)` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION]]);;

let MODULE_BASIS_HOMOMORPHISM_EXISTS = prove
 (`!r G (e:A->B->B) H (e':A->C->C) b (v:B->C).
        module r (G,e) /\ module r (H,e') /\
        module_basis r (G,e) b /\ (!y. y IN b ==> v y IN group_carrier H)
        ==> ?h. module_homomorphism r ((G,e),(H,e')) h /\
                !y. y IN b ==> h y = v y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (b:B->bool)`;
                 `(G:B group,e:A->B->B)`;
                 `\c:B->A. group_sum G b (\x. (e:A->B->B) (c x) x)`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->B->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\x:B. group_sum H b (\i. (e':A->C->C) ((w:B->B->A) x i) (v i))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                   `free_module (r:A ring) (b:B->bool)`;
                   `(H:C group,e':A->C->C)`; `w:B->B->A`;
                   `\c:B->A. group_sum H b (\i. (e':A->C->C) (c i) (v i))`]
      MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FREE_MODULE;
                 MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(w:B->B->A) y = free_module_basis r b y` SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(w:B->B->A)
       (group_sum G b (\x. (e:A->B->B) (free_module_basis r b y x) x))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `G:B group`; `e:A->B->B`;
                     `\x:B. x`; `y:B`] GROUP_SUM_FREE_MODULE_BASIS) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]];
    MATCH_MP_TAC GROUP_SUM_FREE_MODULE_BASIS THEN ASM_REWRITE_TAC[]]);;

(* A module with a basis is projective: a homomorphism out of it lifts along *)
(* every homomorphism whose image contains its image.                        *)
let MODULE_BASIS_HOMOMORPHISM_LIFT = prove
 (`!r (V:C group#(A->C->C)) (b:C->bool) (N:B group#(A->B->B))
     (P:D group#(A->D->D)) w g.
        module r V /\ module_basis r V b /\ module r N /\
        module_homomorphism r (N,P) w /\ module_homomorphism r (V,P) g /\
        IMAGE g (group_carrier(FST V)) SUBSET IMAGE w (group_carrier(FST N))
        ==> ?f. module_homomorphism r (V,N) f /\
                !x. x IN group_carrier(FST V) ==> w(f x) = g x`,
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o CONJUNCT1 o
    GEN_REWRITE_RULE I [module_independent]) THEN
  SUBGOAL_THEN
   `?v. !y. y IN b
            ==> v y IN group_carrier(FST(N:B group#(A->B->B))) /\
                (w:B->D)(v y) = (g:C->D) y`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(V:C group#(A->C->C))`; `SND(V:C group#(A->C->C))`;
    `FST(N:B group#(A->B->B))`; `SND(N:B group#(A->B->B))`; `b:C->bool`;
    `v:C->B`] MODULE_BASIS_HOMOMORPHISM_EXISTS) THEN
  ASM_SIMP_TAC[PAIR] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `f:C->B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(V:C group#(A->C->C))`; `SND(V:C group#(A->C->C))`;
    `FST(P:D group#(A->D->D))`; `SND(P:D group#(A->D->D))`;
    `(w:B->D) o (f:C->B)`; `g:C->D`; `b:C->bool`]
   MODULE_HOMOMORPHISMS_EQ_ON_SPAN) THEN
  ASM_REWRITE_TAC[PAIR; o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `N:B group#(A->B->B)` THEN ASM_REWRITE_TAC[]);;

let MODULE_BASIS_COORDINATE_FUNCTIONAL = prove
 (`!(r:A ring) G (e:A->B->B) s b0.
        module r (G,e) /\ FINITE s /\ module_basis r (G,e) s /\ b0 IN s
        ==> ?lam. module_homomorphism r ((G,e),ring_module r) lam /\
                  !c. (!b. b IN s ==> c b IN ring_carrier r)
                      ==> lam(group_sum G s (\b. e (c b) b)) = c b0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `ring_additive_group (r:A ring)`; `ring_mul (r:A ring)`;
                 `s:B->bool`;
                 `\y:B. if y = b0 then ring_1 r else ring_0 (r:A ring)`]
    MODULE_BASIS_HOMOMORPHISM_EXISTS) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `lam:B->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:B->A` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP MODULE_BASIS_IMP_SUBSET) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_module; FST; SND] o
    GEN_REWRITE_RULE I [module_homomorphism]) THEN
  MP_TAC(ISPECL [`G:B group`; `ring_additive_group (r:A ring)`; `lam:B->A`;
                 `s:B->bool`; `\y:B. (e:A->B->B) (c y) y`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; ABELIAN_RING_ADDITIVE_GROUP] THEN
    ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP; MODULE_SMUL];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; o_DEF] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r s (\y:B. if y = b0 then (c:B->A) b0 else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA]]);;

(* The dual family of a basis that is given as an injective family q i (i in *)
(* s): functionals f k with f k (q i) = 1 for i = k and 0 otherwise, so that *)
(* f k is zero on the span of the q i with i in a set t without k.           *)
let MODULE_DUAL_BASIS_EXISTS = prove
 (`!r (G:B group) (e:A->B->B) (q:K->B) s.
        module r (G,e) /\
        (!i j. i IN s /\ j IN s /\ q i = q j ==> i = j) /\
        module_basis r (G,e) (IMAGE q s)
        ==> ?f. (!k. k IN s
                     ==> module_homomorphism r ((G,e),ring_module r) (f k)) /\
                (!k i. k IN s /\ i IN s
                       ==> f k (q i) = if i = k then ring_1 r else ring_0 r) /\
                (!k t z. k IN s /\ t SUBSET s /\ ~(k IN t) /\
                         z IN module_span r (G,e) (IMAGE q t)
                         ==> f k z = ring_0 r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. ?h. k IN s
            ==> module_homomorphism r
                 ((G:B group,e:A->B->B),ring_module r) h /\
                !y. y IN IMAGE (q:K->B) s
                    ==> h y = if y = q k then ring_1 r else ring_0 r`
  MP_TAC THENL
   [X_GEN_TAC `k:K` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                   `ring_additive_group (r:A ring)`; `ring_mul (r:A ring)`;
                   `IMAGE (q:K->B) s`;
                   `\y:B. if y = (q:K->B) k then ring_1 r
                          else ring_0 (r:A ring)`]
      MODULE_BASIS_HOMOMORPHISM_EXISTS) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    ANTS_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[RING_0; RING_1];
      REWRITE_TAC[]];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:K->B->A` (LABEL_TAC "f"))] THEN
  EXISTS_TAC `f:K->B->A` THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`k:K`; `i:K`] THEN STRIP_TAC THEN
    REMOVE_THEN "f" (MP_TAC o SPEC `k:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(q:K->B) i` o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[];
    STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`k:K`; `t:K->bool`; `z:B`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `module_span r (G:B group,e:A->B->B) (IMAGE (q:K->B) t) SUBSET
      group_kernel (G,ring_additive_group r) ((f:K->B->A) k)`
    MP_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                       `ring_additive_group (r:A ring)`; `ring_mul (r:A ring)`;
                       `(f:K->B->A) k`] SUBMODULE_GROUP_KERNEL) THEN
        REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `j:K` STRIP_ASSUME_TAC)) THEN
        REWRITE_TAC[group_kernel; IN_ELIM_THM; RING_ADDITIVE_GROUP] THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(j:K) IN s /\ ~(j = k)` STRIP_ASSUME_TAC THENL
         [ASM SET_TAC[]; ASM_SIMP_TAC[]]];
      REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM; RING_ADDITIVE_GROUP] THEN
      DISCH_THEN(MP_TAC o SPEC `z:B`) THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Finite free modules. finite_free_module r M means that M has a finite     *)
(* basis: a module is finite free exactly when it is isomorphic to           *)
(* free_module r {i | i < n} for some n. Finite products of finite free      *)
(* modules are finite free.                                                  *)
(* ------------------------------------------------------------------------- *)

let finite_free_module = new_definition
 `finite_free_module (r:A ring) (M:B group#(A->B->B)) <=>
        ?b. FINITE b /\ module_basis r M b`;;

let FINITE_FREE_MODULE_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool).
        FINITE k ==> finite_free_module r (free_module r k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_free_module] THEN
  EXISTS_TAC `IMAGE (free_module_basis (r:A ring) (k:K->bool)) k` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; MODULE_BASIS_FREE_MODULE]);;

let ISOMORPHIC_MODULE_FINITE_FREENESS = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ isomorphic_module r (M,N)
        ==> (finite_free_module r M <=> finite_free_module r N)`,
  let lemma = prove
   (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
          module r M /\ isomorphic_module r (M,N) /\ finite_free_module r M
          ==> finite_free_module r N`,
    REWRITE_TAC[finite_free_module; isomorphic_module] THEN
    REPEAT STRIP_TAC THEN EXISTS_TAC `IMAGE (f:B->C) b` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    ASM_MESON_TAC[MODULE_BASIS_ISOMORPHIC_IMAGE_GEN]) in
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`] lemma) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL
     [`r:A ring`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`] lemma) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[MODULE_ISOMORPHIC_IMAGE];
      ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN ASM_REWRITE_TAC[]]]);;

let FINITE_FREE_IMP_FINITELY_GENERATED_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        finite_free_module r M ==> finitely_generated_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM; finite_free_module; finitely_generated_module;
              module_basis] THEN
  MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET]);;

let FINITE_FREE_MODULE_TRIVIAL = prove
 (`!r (M:B group#(A->B->B)).
        trivial_group(FST M) ==> finite_free_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; finite_free_module] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  DISCH_TAC THEN EXISTS_TAC `{}:B->bool` THEN
  REWRITE_TAC[FINITE_EMPTY; module_basis; MODULE_INDEPENDENT_EMPTY] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[MODULE_SPAN_SUBSET] THEN
  FIRST_X_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [trivial_group]) THEN
  REWRITE_TAC[SING_SUBSET; MODULE_SPAN_0]);;

let FINITE_FREE_MODULE_RING_MODULE = prove
 (`!r:A ring. finite_free_module r (ring_module r)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) {one}`;
                 `ring_module (r:A ring)`]
    ISOMORPHIC_MODULE_FINITE_FREENESS) THEN
  SIMP_TAC[MODULE_FREE_MODULE; FINITE_SING;
           FINITE_FREE_MODULE_FREE_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `one`; `\i:1. ring_module (r:A ring)`]
    ISOMORPHIC_SUM_MODULE_SING) THEN
  REWRITE_TAC[free_module]);;

let FINITE_FREE_MODULE_EQ_ISOMORPHIC = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (finite_free_module r M <=>
             ?n. isomorphic_module r (free_module r {i:num | i < n},M))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[finite_free_module; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `b:B->bool` THEN STRIP_TAC THEN
    EXISTS_TAC `CARD(b:B->bool)` THEN
    MATCH_MP_TAC(ISPECL
     [`r:A ring`; `free_module (r:A ring) {i:num | i < CARD(b:B->bool)}`;
      `free_module (r:A ring) (b:B->bool)`] ISOMORPHIC_MODULE_TRANS) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISOMORPHIC_FREE_MODULE_CARD THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
      MATCH_MP_TAC ISOMORPHIC_MODULE_FREE_MODULE_BASIS THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) {i:num | i < n}`;
                   `M:B group#(A->B->B)`]
      ISOMORPHIC_MODULE_FINITE_FREENESS) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_FREE_MODULE_FREE_MODULE;
                 FINITE_NUMSEG_LT]]);;

let FINITE_FREE_MODULE_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\
        finite_free_module r M /\ finite_free_module r N
        ==> finite_free_module r (prod_module M N)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `module r (M:B group#(A->B->B))` THEN
  ASM_CASES_TAC `module r (N:C group#(A->C->C))` THEN
  ASM_SIMP_TAC[FINITE_FREE_MODULE_EQ_ISOMORPHIC; MODULE_PROD_MODULE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_TAC `m:num`) (X_CHOOSE_TAC `n:num`)) THEN
  EXISTS_TAC `m + n:num` THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) {i:num | i < m + n}`;
    `prod_module (free_module (r:A ring) {i:num | i < m})
                 (free_module r {i:num | i < n})`]
   ISOMORPHIC_MODULE_TRANS) THEN
  REWRITE_TAC[ISOMORPHIC_FREE_MODULE_PROD_MODULE] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULES THEN ASM_REWRITE_TAC[]);;

let FINITE_FREE_MODULE_PRODUCT_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        FINITE k /\
        (!i. i IN k ==> module r (M i) /\ finite_free_module r (M i))
        ==> finite_free_module r (product_module k M)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [X_GEN_TAC `M:K->B group#(A->B->B)` THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_FREE_MODULE_TRIVIAL THEN
    REWRITE_TAC[product_module; TRIVIAL_PRODUCT_GROUP; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `k:K->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `M:K->B group#(A->B->B)` THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module r (product_module (a INSERT k) (M:K->B group#(A->B->B))) /\
    module r (product_module k (M:K->B group#(A->B->B)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_PRODUCT_MODULE; FORALL_IN_INSERT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `prod_module ((M:K->B group#(A->B->B)) a) (product_module k M)`;
    `product_module (a INSERT k) (M:K->B group#(A->B->B))`]
   ISOMORPHIC_MODULE_FINITE_FREENESS) THEN
  ASM_SIMP_TAC[MODULE_PROD_MODULE; FINITE_FREE_MODULE_PROD_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
  ASM_SIMP_TAC[ISOMORPHIC_PRODUCT_MODULE_INSERT]);;

(* ------------------------------------------------------------------------- *)
(* The module Hom_r(M,N) of homomorphisms. hom_module r (M,N) is the module  *)
(* on the homomorphisms that are extensional on the carrier of M (so that    *)
(* each homomorphism occurs once), in the product of copies of N indexed by  *)
(* the carrier of M; that r is commutative is what makes the scalar          *)
(* multiples linear again. Sums and differences in Hom are pointwise.        *)
(* Composition with a fixed homomorphism on either side is linear, so that   *)
(* isomorphic modules have isomorphic Hom modules. Hom(r,M) is isomorphic to *)
(* M; Hom out of a free module, or out of a module with a basis, is a        *)
(* product of copies of the target, so that Hom(M,N) is finite free if M and *)
(* N are; and Hom into a product is the product of the Hom modules.          *)
(* ------------------------------------------------------------------------- *)

let hom_module = new_definition
 `hom_module (r:A ring) (M:B group#(A->B->B),N:C group#(A->C->C)) =
        module_on (product_module (group_carrier(FST M)) (\x. N))
                  {f | f IN EXTENSIONAL (group_carrier(FST M)) /\
                       module_homomorphism r (M,N) f}`;;

let HOM_MODULE_PAIR = prove
 (`!r G (e:A->B->B) H (e':A->C->C).
        hom_module r ((G,e),(H,e')) =
        subgroup_generated (product_group (group_carrier G) (\x. H))
          {f | f IN EXTENSIONAL (group_carrier G) /\
               module_homomorphism r ((G,e),(H,e')) f},
        (\a f. RESTRICTION (group_carrier G) (\x. e' a (f x)))`,
  REWRITE_TAC[hom_module; module_on; product_module]);;

let SUBMODULE_HOM_MODULE = prove
 (`!r G (e:A->B->B) H (e':A->C->C).
        module r (G,e) /\ module r (H,e')
        ==> submodule r
             (product_group (group_carrier G) (\x. H),
              (\a f. RESTRICTION (group_carrier G) (\x. e' a (f x))))
             {f | f IN EXTENSIONAL (group_carrier G) /\
                  module_homomorphism r ((G,e),(H,e')) f}`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP MODULE_IMP_ABELIAN_GROUP
    (ASSUME `module r (H:C group,e':A->C->C)`)) THEN
  REWRITE_TAC[submodule; subgroup_of; PRODUCT_GROUP; SUBSET; IN_ELIM_THM] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; module_homomorphism;
              SET_RULE `EXTENSIONAL s (f:B->C) <=> f IN EXTENSIONAL s`] THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; GROUP_HOMOMORPHISM_RESTRICTION] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`a:A`; `f:B->C`] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `H:C group`; `e':A->C->C`; `a:A`]
                    GROUP_HOMOMORPHISM_MODULE_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:B group`; `H:C group`; `H:C group`; `f:B->C`;
                     `(e':A->C->C) a`] GROUP_HOMOMORPHISM_COMPOSE) THEN
      ASM_REWRITE_TAC[o_DEF];
      MAP_EVERY X_GEN_TAC [`b:A`; `x:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(e:A->B->B) b x IN group_carrier G` ASSUME_TAC THENL
       [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(f:B->C) x IN group_carrier H` ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                    FORALL_IN_IMAGE]) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      MP_TAC(MATCH_MP MODULE_MUL_SMUL
        (ASSUME `module r (H:C group,e':A->C->C)`)) THEN
      DISCH_THEN(fun th ->
        MP_TAC(SPECL [`a:A`; `b:A`; `(f:B->C) x`] th) THEN
        MP_TAC(SPECL [`b:A`; `a:A`; `(f:B->C) x`] th)) THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[RING_MUL_SYM]]] THEN
  CONJ_TAC THENL
   [SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM_TRIVIAL] THEN
    MODULE_ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `f:B->C` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:B group`; `H:C group`; `H:C group`; `f:B->C`;
                     `group_inv (H:C group)`] GROUP_HOMOMORPHISM_COMPOSE) THEN
      ASM_REWRITE_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION; o_DEF];
      RULE_ASSUM_TAC(REWRITE_RULE
       [group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
      MODULE_ASM_SIMP_TAC[RESTRICTION]];
    MAP_EVERY X_GEN_TAC [`f:B->C`; `g:B->C`] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL THEN ASM_REWRITE_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE
       [group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
      MODULE_ASM_SIMP_TAC[RESTRICTION]]]);;

let MODULE_HOM_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> module r (hom_module r (M,N))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[HOM_MODULE_PAIR] THEN
  MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_SIMP_TAC[SUBMODULE_HOM_MODULE] THEN
  MP_TAC(ISPECL [`r:A ring`; `group_carrier G:B->bool`;
                 `\x:B. (H:C group),(e':A->C->C)`]
        MODULE_PRODUCT_MODULE) THEN
  ASM_REWRITE_TAC[product_module]);;

let CARRIER_HOM_MODULE = prove
 (`!r G (e:A->B->B) H (e':A->C->C).
        module r (G,e) /\ module r (H,e')
        ==> group_carrier(FST(hom_module r ((G,e),(H,e')))) =
            {f | f IN EXTENSIONAL (group_carrier G) /\
                 module_homomorphism r ((G,e),(H,e')) f}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HOM_MODULE_PAIR] THEN
  MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
  ASM_SMT_TAC[SUBMODULE_HOM_MODULE; SUBMODULE_IMP_SUBGROUP]);;

let HOM_MODULE = prove
 (`(!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> group_carrier(FST(hom_module r (M,N))) =
            {f | f IN EXTENSIONAL (group_carrier(FST M)) /\
                 module_homomorphism r (M,N) f}) /\
   (!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        group_id(FST(hom_module r (M,N))) =
        RESTRICTION (group_carrier(FST M)) (\x. group_id(FST N))) /\
   (!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        group_inv(FST(hom_module r (M,N))) =
        \f. RESTRICTION (group_carrier(FST M))
                        (\x. group_inv (FST N) (f x))) /\
   (!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        group_mul(FST(hom_module r (M,N))) =
        \f g. RESTRICTION (group_carrier(FST M))
                          (\x. group_mul (FST N) (f x) (g x))) /\
   (!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        SND(hom_module r (M,N)) =
        \a f. RESTRICTION (group_carrier(FST M)) (\x. SND N a (f x)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THENL
   [SIMP_TAC[CARRIER_HOM_MODULE]; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  REWRITE_TAC[HOM_MODULE_PAIR; SUBGROUP_GENERATED; PRODUCT_GROUP]);;

(* The module Hom(M,N) and its components in one theorem, to be instantiated *)
(* at given modules M and N.                                                 *)
let HOM_MODULE_CLAUSES = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> module r (hom_module r (M,N)) /\
            group_carrier(FST(hom_module r (M,N))) =
            {f | f IN EXTENSIONAL (group_carrier(FST M)) /\
                 module_homomorphism r (M,N) f} /\
            group_id(FST(hom_module r (M,N))) =
            RESTRICTION (group_carrier(FST M)) (\x. group_id(FST N)) /\
            group_inv(FST(hom_module r (M,N))) =
            (\f. RESTRICTION (group_carrier(FST M))
                             (\x. group_inv (FST N) (f x))) /\
            group_mul(FST(hom_module r (M,N))) =
            (\f g. RESTRICTION (group_carrier(FST M))
                               (\x. group_mul (FST N) (f x) (g x))) /\
            SND(hom_module r (M,N)) =
            (\a f. RESTRICTION (group_carrier(FST M)) (\x. SND N a (f x)))`,
  SIMP_TAC[MODULE_HOM_MODULE; HOM_MODULE]);;

let HOM_MODULE_IMP_GROUP_HOMOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\
        f IN group_carrier(FST(hom_module r (M,N)))
        ==> group_homomorphism(FST M,FST N) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
  EXISTS_TAC `r:A ring` THEN
  UNDISCH_TAC `(f:B->C) IN group_carrier(FST(hom_module r
                 ((M:B group#(A->B->B)),(N:C group#(A->C->C)))))` THEN
  ASM_SIMP_TAC[HOM_MODULE; IN_ELIM_THM]);;

let HOM_MODULE_IMP_MODULE_HOMOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\
        f IN group_carrier(FST(hom_module r (M,N)))
        ==> module_homomorphism r (M,N) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(f:B->C) IN group_carrier(FST(hom_module r
                 ((M:B group#(A->B->B)),(N:C group#(A->C->C)))))` THEN
  ASM_SIMP_TAC[HOM_MODULE; IN_ELIM_THM]);;

let HOM_MODULE_IMP_EXTENSIONAL = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\
        f IN group_carrier(FST(hom_module r (M,N)))
        ==> f IN EXTENSIONAL (group_carrier(FST M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(f:B->C) IN group_carrier(FST(hom_module r
                 ((M:B group#(A->B->B)),(N:C group#(A->C->C)))))` THEN
  ASM_SIMP_TAC[HOM_MODULE; IN_ELIM_THM]);;

let IN_HOM_MODULE_RESTRICTION = prove
 (`!r (G:B group) (e:A->B->B) (P:C group) (g:A->C->C) f.
        module r (G,e) /\ module r (P,g) /\
        module_homomorphism r ((G,e),(P,g)) f
        ==> RESTRICTION (group_carrier G) f IN
            group_carrier(FST(hom_module r ((G,e),(P,g))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CARRIER_HOM_MODULE; IN_ELIM_THM] THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `f:B->C` THEN ASM_SIMP_TAC[RESTRICTION]);;

let HOM_MODULE_MUL_APPLY = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g x.
        x IN group_carrier(FST M)
        ==> group_mul (FST(hom_module r (M,N))) f g x =
            group_mul (FST N) (f x) (g x)`,
  SIMP_TAC[HOM_MODULE; RESTRICTION]);;

let HOM_MODULE_DIV_APPLY = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g x.
        x IN group_carrier(FST M)
        ==> group_div (FST(hom_module r (M,N))) f g x =
            group_div (FST N) (f x) (g x)`,
  SIMP_TAC[group_div; HOM_MODULE; RESTRICTION]);;

let FINITE_HOM_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        FINITE(group_carrier(FST M)) /\ FINITE(group_carrier(FST N))
        ==> FINITE(group_carrier(FST(hom_module r (M,N))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hom_module; module_on; product_module] THEN
  MATCH_MP_TAC FINITE_SUBGROUP_GENERATED THEN
  ASM_REWRITE_TAC[FINITE_PRODUCT_GROUP] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `group_carrier(FST(M:B group#(A->B->B)))` THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]);;

let SUBMODULE_HOM_MODULE_PRESERVING = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) s t.
        module r M /\ module r N /\ s SUBSET group_carrier(FST M) /\
        submodule r N t
        ==> submodule r (hom_module r (M,N))
             {f | f IN group_carrier(FST(hom_module r (M,N))) /\
                  !x. x IN s ==> f x IN t}`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[] THEN
  SUBGOAL_THEN
   `module r (hom_module r (M:B group#(A->B->B),(N:C group#(A->C->C))))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_HOM_MODULE]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL;
               MATCH_MP MODULE_SMUL_GEN
                (ASSUME `module r (hom_module r (M:B group#(A->B->B),
                                                (N:C group#(A->C->C))))`)] THEN
  REWRITE_TAC[HOM_MODULE] THEN
  SUBGOAL_THEN `!x:B. x IN s ==> x IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `submodule r (N:C group#(A->C->C)) t` THEN
  UNDISCH_TAC `module r (N:C group#(A->C->C))` THEN
  SPEC_TAC(`N:C group#(A->C->C)`,`N:C group#(A->C->C)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`G:C group`; `g:A->C->C`] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_CLOSED) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION]);;

let SUBMODULE_HOM_MODULE_VANISHING = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) s.
        module r M /\ module r N /\ s SUBSET group_carrier(FST M)
        ==> submodule r (hom_module r (M,N))
             {f | f IN group_carrier(FST(hom_module r (M,N))) /\
                  !x. x IN s ==> f x = group_id(FST N)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `s:B->bool`; `{group_id(FST(N:C group#(A->C->C)))}`]
    SUBMODULE_HOM_MODULE_PRESERVING) THEN
  ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(N:C group#(A->C->C))`;
                 `SND(N:C group#(A->C->C))`] SUBMODULE_TRIVIAL) THEN
  ASM_REWRITE_TAC[PAIR]);;

let HOM_MODULE_POSTCOMPOSE = prove
 (`!r (G:B group) (e:A->B->B) (N:C group) (eN:A->C->C) (P:D group)
    (eP:A->D->D) q.
        module r (G,e) /\ module_homomorphism r ((N,eN),(P,eP)) q
        ==> module_homomorphism r
             (hom_module r ((G,e),(N,eN)),hom_module r ((G,e),(P,eP)))
             (\f. RESTRICTION (group_carrier G) (q o f))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_PAIR]) THEN
  GEN_REWRITE_TAC I [module_homomorphism] THEN
  REWRITE_TAC[HOM_MODULE_PAIR] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS THEN
    ASM_REWRITE_TAC[o_DEF; GROUP_HOMOMORPHISM_PRODUCT; ETA_AX] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `f:B->C` THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(q:C->D) o (f:B->C)` THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(N:C group,(eN:A->C->C))` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `f:B->C`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `x:B` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP
     (REWRITE_RULE[SUBSET] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET)) THEN
    REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN ASM_SIMP_TAC[]]);;

let HOM_MODULE_PRECOMPOSE = prove
 (`!r (G:B group) (e:A->B->B) (G':C group) (e':A->C->C) (N:D group)
    (eN:A->D->D) q.
        module r (G',e') /\ module_homomorphism r ((G',e'),(G,e)) q
        ==> module_homomorphism r
             (hom_module r ((G,e),(N,eN)),hom_module r ((G',e'),(N,eN)))
             (\f. RESTRICTION (group_carrier G') (f o q))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G' ==> (q:C->B) x IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER; FST]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [module_homomorphism] THEN
  REWRITE_TAC[HOM_MODULE_PAIR] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS THEN CONJ_TAC THENL
     [REWRITE_TAC[GROUP_HOMOMORPHISM_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                  RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; o_THM] THEN
      MP_TAC(ISPECL [`\x:B. (N:D group)`; `group_carrier(G:B group)`;
                     `(q:C->B) x`] GROUP_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                  RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `f:B->D` THEN STRIP_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
      EXISTS_TAC `(f:B->D) o (q:C->B)` THEN ASM_SIMP_TAC[RESTRICTION] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(G:B group,(e:A->B->B))` THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`a:A`; `f:B->D`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `x:C` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

let HOM_MODULE_PREPOSTCOMPOSE = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) (N:D group#(A->D->D))
    (N':E group#(A->E->E)) q u.
     module r M' /\
     module_homomorphism r (M',M) q /\ module_homomorphism r (N,N') u
     ==> module_homomorphism r (hom_module r (M,N),hom_module r (M',N'))
           (\f. RESTRICTION (group_carrier(FST M')) (u o f o q))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`;
    `N:D group`; `eN:A->D->D`; `N':E group`; `eN':A->E->E`;
    `q:C->B`; `u:D->E`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(\f:B->D. RESTRICTION (group_carrier G') ((u:D->E) o f o (q:C->B))) =
    (\g. RESTRICTION (group_carrier G') (u o g)) o
    (\f. RESTRICTION (group_carrier G') (f o q))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN MESON_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE] THEN
  EXISTS_TAC
   `hom_module r ((G':C group,e':A->C->C),(N:D group,eN:A->D->D))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOM_MODULE_PRECOMPOSE;
    MATCH_MP_TAC HOM_MODULE_POSTCOMPOSE] THEN
  ASM_REWRITE_TAC[]);;

let ISOMORPHIC_HOM_MODULES = prove
 (`!r (G:B group) (e:A->B->B) (G':C group) (e':A->C->C) (N:D group)
    (eN:A->D->D) (N':E group) (eN':A->E->E).
        module r (G,e) /\
        isomorphic_module r ((G,e),(G',e')) /\
        isomorphic_module r ((N,eN),(N',eN'))
        ==> isomorphic_module r
             (hom_module r ((G,e),(N,eN)),hom_module r ((G',e'),(N',eN')))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module r (G':C group,e':A->C->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_ISOMORPHIC_IMAGE]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [isomorphic_module])) THEN
  REWRITE_TAC[module_isomorphism; module_isomorphisms; FST;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:B->C`; `f':C->B`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`q:D->E`; `q':E->D`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (f:B->C) x IN group_carrier G') /\
    (!x. x IN group_carrier G' ==> (f':C->B) x IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER; FST]; ALL_TAC] THEN
  REWRITE_TAC[isomorphic_module; module_isomorphism] THEN
  MAP_EVERY EXISTS_TAC
   [`(\g:C->D. RESTRICTION (group_carrier G') ((q:D->E) o g)) o
     (\h:B->D. RESTRICTION (group_carrier G') (h o (f':C->B)))`;
    `(\g:B->E. RESTRICTION (group_carrier G) ((q':E->D) o g)) o
     (\h:C->E. RESTRICTION (group_carrier G) (h o (f:B->C)))`] THEN
  REWRITE_TAC[module_isomorphisms] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `hom_module r
                ((G':C group,(e':A->C->C)),(N:D group,(eN:A->D->D)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOM_MODULE_PRECOMPOSE; MATCH_MP_TAC
      HOM_MODULE_POSTCOMPOSE] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `hom_module r
                ((G:B group,(e:A->B->B)),(N':E group,(eN':A->E->E)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOM_MODULE_PRECOMPOSE; MATCH_MP_TAC
      HOM_MODULE_POSTCOMPOSE] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC; ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[HOM_MODULE_PAIR] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[SUBSET] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET)) THEN
  REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; IN_EXTENSIONAL;
              SET_RULE `EXTENSIONAL s (f:X->Y) <=> f IN EXTENSIONAL s`] THEN
  STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let HOM_MODULE_POSTCOMPOSE_ISOMORPHISM = prove
 (`!r (V:C group#(A->C->C)) (M:B group#(A->B->B)) (N:D group#(A->D->D)) u.
     module r V /\ module_isomorphism r (M,N) u
     ==> module_isomorphism r (hom_module r (V,M),hom_module r (V,N))
           (\f. RESTRICTION (group_carrier(FST V)) (u o f))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `V:C group`; `eV:A->C->C`; `M:B group`; `eM:A->B->B`;
    `N:D group`; `eN:A->D->D`; `u:B->D`] THEN
  REWRITE_TAC[module_isomorphism; module_isomorphisms; FST] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `w:D->B` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\g:C->D. RESTRICTION (group_carrier V) ((w:D->B) o g)` THEN
  ASM_SIMP_TAC[HOM_MODULE_POSTCOMPOSE] THEN
  CONJ_TAC THEN GEN_TAC THEN REWRITE_TAC[HOM_MODULE_PAIR] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[SUBSET] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET)) THEN
  REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; IN_EXTENSIONAL;
              SET_RULE `EXTENSIONAL s (f:X->Y) <=> f IN EXTENSIONAL s`] THEN
  STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

(* Hom(r,M) is M: evaluation at 1 is an isomorphism, with the inverse        *)
(* x |-> (a |-> a x).                                                        *)
let MODULE_ISOMORPHISM_HOM_MODULE_RING_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> module_isomorphism r (hom_module r (ring_module r,M),M)
              (\f. f(ring_1 r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `hom_module r (ring_module r,(M:B group#(A->B->B)))`;
    `M:B group#(A->B->B)`; `\f:A->B. f(ring_1 r:A)`;
    `\x:B. RESTRICTION (ring_carrier (r:A ring))
                       (\a:A. SND (M:B group#(A->B->B)) a x)`]
   MODULE_ISOMORPHISM_FROM_INVERSE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[MODULE_HOM_MODULE; MODULE_RING_MODULE] THEN
  SUBGOAL_THEN
   `group_carrier(FST(ring_module (r:A ring))) = ring_carrier r /\
    SND(ring_module (r:A ring)) = ring_mul r`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_module; FST; SND; RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(FST(hom_module r (ring_module r,M)))
        ==> f IN EXTENSIONAL (ring_carrier r) /\
            module_homomorphism r (ring_module r,(M:B group#(A->B->B))) f`
  (LABEL_TAC "hom") THENL
   [X_GEN_TAC `f:A->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_module (r:A ring)`;
                   `M:B group#(A->B->B)`; `f:A->B`]
        HOM_MODULE_IMP_EXTENSIONAL) THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_module (r:A ring)`;
                   `M:B group#(A->B->B)`; `f:A->B`]
        HOM_MODULE_IMP_MODULE_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `f:A->B` THEN DISCH_TAC THEN
      REMOVE_THEN "hom" (MP_TAC o SPEC `f:A->B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        CONJUNCT2) THEN
      ASM_SIMP_TAC[RING_1];
      REPEAT STRIP_TAC THEN REWRITE_TAC[HOM_MODULE] THEN
      ASM_REWRITE_TAC[RESTRICTION; RING_1];
      REPEAT STRIP_TAC THEN REWRITE_TAC[HOM_MODULE] THEN
      ASM_REWRITE_TAC[RESTRICTION; RING_1]];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `ring_additive_group (r:A ring)`; `ring_mul (r:A ring)`;
        `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
        `\a:A. SND (M:B group#(A->B->B)) a x`]
       IN_HOM_MODULE_RESTRICTION) THEN
      REWRITE_TAC[PAIR; GSYM ring_module; RING_ADDITIVE_GROUP] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MODULE_RING_MODULE; MODULE_HOMOMORPHISM_RING_MODULE_SMUL];
      REWRITE_TAC[RESTRICTION; RING_1] THEN
      ASM_MESON_TAC[MODULE_1_SMUL_GEN]];
    X_GEN_TAC `f:A->B` THEN DISCH_TAC THEN
    REMOVE_THEN "hom" (MP_TAC o SPEC `f:A->B`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `ring_carrier (r:A ring)` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `ring_1 r:A`] o CONJUNCT2 o
      GEN_REWRITE_RULE I [module_homomorphism]) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID]]);;

(* Hom(free_module r k,N) is the product of copies of N indexed by k: a      *)
(* homomorphism out of the free module is determined by its values on the    *)
(* basis, and these can be chosen freely.                                    *)
let MODULE_ISOMORPHISM_HOM_MODULE_FREE_MODULE = prove
 (`!r (k:K->bool) (N:B group#(A->B->B)).
        module r N
        ==> module_isomorphism r
             (hom_module r (free_module r k,N),product_module k (\i. N))
             (\f. RESTRICTION k (\i. f(free_module_basis r k i)))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `k:K->bool`; `G:B group`; `e:A->B->B`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_FREE_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`]
    FREE_MODULE_BASIS_IN_FREE_MODULE) THEN
  ABBREV_TAC `fm = free_module (r:A ring) (k:K->bool)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier
              (FST(hom_module r
                    (fm:(K->A)group#(A->(K->A)->(K->A)),
                     (G:B group,e:A->B->B))))
        ==> module_homomorphism r (fm,(G,e)) f /\
            f IN EXTENSIONAL (group_carrier(FST fm)) /\
            !i:K. f(free_module_basis r k i) IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[HOM_MODULE; IN_ELIM_THM] THEN X_GEN_TAC `f:(K->A)->B` THEN
    STRIP_TAC THEN X_GEN_TAC `i:K` THEN
    FIRST_ASSUM(MP_TAC o SPEC `free_module_basis (r:A ring) (k:K->bool) i` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM; MODULE_HOM_MODULE] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE; PRODUCT_MODULE; HOM_MODULE;
                RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION;
                FST; SND] THEN
    ASM_SIMP_TAC[RESTRICTION];
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PRODUCT_MODULE; FST] THEN
    ASM_SIMP_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_IMAGE] THEN
    X_GEN_TAC `y:K->B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `G:B group`; `e:A->B->B`;
                   `y:K->B`] FREE_MODULE_UNIVERSAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:(K->A)->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `RESTRICTION
       (group_carrier(FST(fm:(K->A)group#(A->(K->A)->(K->A)))))
       (h:(K->A)->B)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RESTRICTION_UNIQUE_ALT; RESTRICTION];
      MP_TAC(ISPECL
       [`r:A ring`; `FST(fm:(K->A)group#(A->(K->A)->(K->A)))`;
        `SND(fm:(K->A)group#(A->(K->A)->(K->A)))`; `G:B group`;
        `e:A->B->B`; `h:(K->A)->B`] IN_HOM_MODULE_RESTRICTION) THEN
      ASM_REWRITE_TAC[PAIR]];
    MAP_EVERY X_GEN_TAC [`f:(K->A)->B`; `g:(K->A)->B`] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(fm:(K->A)group#(A->(K->A)->(K->A))))` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `(G:B group,e:A->B->B)`;
                   `f:(K->A)->B`; `g:(K->A)->B`]
      MODULE_HOMOMORPHISMS_EQ_FROM_FREE_MODULE) THEN
    ASM_SIMP_TAC[]]);;

let ISOMORPHIC_HOM_MODULE_BASIS = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) b.
        module r M /\ module r N /\ module_basis r M b
        ==> isomorphic_module r
             (hom_module r (M,N),product_module b (\i. N))`,
  REPEAT STRIP_TAC THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `hom_module r (free_module r (b:B->bool),N:C group#(A->C->C))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
      `FST(free_module (r:A ring) (b:B->bool))`;
      `SND(free_module (r:A ring) (b:B->bool))`;
      `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
      `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`]
     ISOMORPHIC_HOM_MODULES) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ISOMORPHIC_MODULE_REFL] THEN
    ONCE_REWRITE_TAC[ISOMORPHIC_MODULE_SYM] THEN
    ASM_SIMP_TAC[ISOMORPHIC_MODULE_FREE_MODULE_BASIS];
    ASM_MESON_TAC[MODULE_ISOMORPHISM_HOM_MODULE_FREE_MODULE;
                  MODULE_ISOMORPHISM_IMP_ISOMORPHIC]]);;

let FINITE_FREE_MODULE_HOM_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\
        finite_free_module r M /\ finite_free_module r N
        ==> finite_free_module r (hom_module r (M,N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `finite_free_module r (M:B group#(A->B->B))` THEN
  GEN_REWRITE_TAC LAND_CONV [finite_free_module] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `b:B->bool`] ISOMORPHIC_HOM_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `hom_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    `product_module (b:B->bool) (\i. N:C group#(A->C->C))`]
   ISOMORPHIC_MODULE_FINITE_FREENESS) THEN
  ASM_SIMP_TAC[MODULE_HOM_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC FINITE_FREE_MODULE_PRODUCT_MODULE THEN ASM_REWRITE_TAC[]);;

(* Hom(V,-) of a product of modules M i is the product of the Hom(V,M i), by *)
(* the map that takes f to the family of its components.                     *)
let MODULE_ISOMORPHISM_HOM_MODULE_PRODUCT_MODULE = prove
 (`!r k (V:C group#(A->C->C)) (M:J->B group#(A->B->B)).
        module r V /\ (!i. i IN k ==> module r (M i))
        ==> module_isomorphism r
             (hom_module r (V,product_module k M),
              product_module k (\i. hom_module r (V,M i)))
             (\f. RESTRICTION k
                   (\i. RESTRICTION (group_carrier(FST V)) (\v. f v i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (hom_module r ((V:C group#(A->C->C)),
                    product_module k (M:J->B group#(A->B->B))),
      product_module k (\i. hom_module r (V,M i)))
     (\f. RESTRICTION k
           (\i. RESTRICTION (group_carrier(FST V)) (\v. f v i)))`
  (LABEL_TAC "hom") THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE THEN
    X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `V:C group#(A->C->C)`;
      `product_module k (M:J->B group#(A->B->B))`;
      `(M:J->B group#(A->B->B)) i`; `\x:J->B. x i`]
     (MODULE_VAR_RULE HOM_MODULE_POSTCOMPOSE)) THEN
    ASM_SIMP_TAC[o_DEF; MODULE_HOMOMORPHISM_PRODUCT_PROJECTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `hom_module r ((V:C group#(A->C->C)),
                   product_module k (M:J->B group#(A->B->B)))`;
    `product_module k (\i. hom_module r ((V:C group#(A->C->C)),
                                          (M:J->B group#(A->B->B)) i))`;
    `\f:C->J->B. RESTRICTION k
                  (\i. RESTRICTION (group_carrier(FST(V:C group#(A->C->C))))
                         (\v. f v i))`;
    `\y:J->C->B. RESTRICTION (group_carrier(FST(V:C group#(A->C->C))))
                  (\v. RESTRICTION k (\i. y i v))`]
   MODULE_ISOMORPHISM_FROM_INVERSE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[HOM_MODULE; MODULE_HOM_MODULE; MODULE_PRODUCT_MODULE] THEN
  REWRITE_TAC[CONJUNCT1 PRODUCT_MODULE; IN_CARTESIAN_PRODUCT] THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> group_carrier(FST(hom_module r ((V:C group#(A->C->C)),
                                            (M:J->B group#(A->B->B)) i))) =
            {f | f IN EXTENSIONAL (group_carrier(FST V)) /\
                 module_homomorphism r (V,M i) f}`
  (LABEL_TAC "cHi") THENL
   [X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `V:C group#(A->C->C)`;
                   `(M:J->B group#(A->B->B)) i`]
      HOM_MODULE_CLAUSES) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `V:C group#(A->C->C)`;
                 `product_module k (M:J->B group#(A->B->B))`]
    HOM_MODULE_CLAUSES) THEN
  ASM_SIMP_TAC[MODULE_PRODUCT_MODULE] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th); IN_ELIM_THM]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:J->C->B` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. i IN k
          ==> (y:J->C->B) i IN EXTENSIONAL (group_carrier(FST(V:C
            group#(A->C->C)))) /\
              module_homomorphism r (V,(M:J->B group#(A->B->B)) i) (y i)`
    (LABEL_TAC "yi") THENL
     [X_GEN_TAC `i:J` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:J` o check (is_forall o concl)) THEN
      USE_THEN "cHi" (fun th -> ASM_SIMP_TAC[th; IN_ELIM_THM]);
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ_GEN THEN
      EXISTS_TAC `\v:C. RESTRICTION k (\i:J. (y:J->C->B) i v)` THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `k:J->bool` THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL]; ASM_REWRITE_TAC[IN]; ALL_TAC]
         THEN
      X_GEN_TAC `i:J` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN
      EXISTS_TAC `group_carrier(FST(V:C group#(A->C->C)))` THEN
      ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION]];
    X_GEN_TAC `f:C->J->B` THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(V:C group#(A->C->C)))` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `v:C` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `k:J->bool` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> rand(concl th) = `f:C->J->B`)) THEN
    DISCH_THEN(MP_TAC o SPEC `v:C`) THEN
    ASM_REWRITE_TAC[CONJUNCT1 PRODUCT_MODULE; IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[IN]]);;

(* ------------------------------------------------------------------------- *)
(* Exactness of Hom.                                                         *)
(* ------------------------------------------------------------------------- *)

(* Hom(V,-) is left exact for every module V: it takes a monomorphism u and  *)
(* an exact pair (u,v) to a monomorphism and an exact pair.                  *)
let HOM_MODULE_LEFT_EXACT = prove
 (`!r (V:C group#(A->C->C)) (M1:B group#(A->B->B)) (M2:D group#(A->D->D))
     (M3:E group#(A->E->E)) u v.
        module r V /\ module r M1 /\ module r M2 /\
        module_monomorphism r (M1,M2) u /\
        module_exactness r (M1,M2,M3) (u,v)
        ==> module_monomorphism r (hom_module r (V,M1),hom_module r (V,M2))
              (\f. RESTRICTION (group_carrier(FST V)) (u o f)) /\
            module_exactness r
             (hom_module r (V,M1),hom_module r (V,M2),hom_module r (V,M3))
             ((\f. RESTRICTION (group_carrier(FST V)) (u o f)),
              (\f. RESTRICTION (group_carrier(FST V)) (v o f)))`,
  let hom_post = MODULE_VAR_RULE HOM_MODULE_POSTCOMPOSE
  and hom_id = CONJUNCT1(CONJUNCT2 HOM_MODULE)
  and carrier = CONJUNCT1 HOM_MODULE in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ik" o REWRITE_RULE[group_image; group_kernel])) o
    GEN_REWRITE_RULE I [module_exactness]) THEN
  FIRST_ASSUM(LABEL_TAC "uinj" o CONJUNCT2 o
    REWRITE_RULE[group_monomorphism] o
    MATCH_MP MODULE_MONOMORPHISM_IMP_GROUP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `module_homomorphism r (hom_module r (V,M1),hom_module r (V,M2))
      (\f. RESTRICTION (group_carrier(FST(V:C group#(A->C->C))))
             ((u:B->D) o f))`
   (LABEL_TAC "pu")
  THENL [MATCH_MP_TAC hom_post THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r (hom_module r (V,M2),hom_module r (V,M3))
      (\f. RESTRICTION (group_carrier(FST(V:C group#(A->C->C))))
             ((v:D->E) o f))`
   (LABEL_TAC "pv")
  THENL [MATCH_MP_TAC hom_post THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[module_monomorphism; group_monomorphism;
                  module_exactness] THEN
  USE_THEN "pu" (fun th -> REWRITE_TAC
   [MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th]) THEN
  REWRITE_TAC[group_image; group_kernel; hom_id] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[carrier; IN_ELIM_THM; RESTRICTION_EXTENSION; o_THM] THEN
    MAP_EVERY X_GEN_TAC [`f:C->B`; `f':C->B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(V:C group#(A->C->C)))` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    USE_THEN "uinj" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `g:C->D` THEN ASM_SIMP_TAC[carrier; IN_ELIM_THM] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `f:C->B`
     (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RESTRICTION] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `M1:B group#(A->B->B)` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RESTRICTION_EXTENSION; o_THM] THEN
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
      SUBGOAL_THEN
       `(u:B->D)((f:C->B) x) IN
        IMAGE u (group_carrier(FST(M1:B group#(A->B->B))))`
      MP_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN
        FIRST_ASSUM(MATCH_MP_TAC o
          MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_REWRITE_TAC[];
        USE_THEN "ik" SUBST1_TAC THEN SIMP_TAC[IN_ELIM_THM]]];
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `V:C group#(A->C->C)`; `M1:B group#(A->B->B)`;
      `M2:D group#(A->D->D)`; `g:C->D`; `u:B->D`]
     MODULE_HOMOMORPHISM_MONOMORPHISM_FACTOR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o
          MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:C` o
        GEN_REWRITE_RULE I [RESTRICTION_EXTENSION]) THEN
      ASM_REWRITE_TAC[o_THM];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:C->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier(FST(V:C group#(A->C->C)))) (h:C->B)` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RESTRICTION] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(V:C group#(A->C->C)))` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM]]);;

(* Hom(-,N) takes a short exact sequence whose monomorphism u has a          *)
(* retraction u' to a short exact sequence: a homomorphism h on the first    *)
(* module extends to h o u' on the second.                                   *)
let HOM_MODULE_SHORT_EXACT_SPLIT = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     (N:E group#(A->E->E)) u v u'.
        module r M2 /\ module r N /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        module_homomorphism r (M2,M1) u' /\
        (!x. x IN group_carrier(FST M1) ==> u'(u x) = x)
        ==> short_exact_module_sequence r
             (hom_module r (M3,N),hom_module r (M2,N),hom_module r (M1,N))
             ((\f. RESTRICTION (group_carrier(FST M2)) (f o v)),
              (\f. RESTRICTION (group_carrier(FST M1)) (f o u)))`,
  let hom_pre = MODULE_VAR_RULE HOM_MODULE_PRECOMPOSE
  and hom_id = CONJUNCT1(CONJUNCT2 HOM_MODULE)
  and carrier = CONJUNCT1 HOM_MODULE in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [short_exact_module_sequence]) THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ik" o REWRITE_RULE[group_image; group_kernel])) o
    GEN_REWRITE_RULE I [module_exactness]) THEN
  FIRST_ASSUM(LABEL_TAC "vsurj" o CONJUNCT2 o
    REWRITE_RULE[group_epimorphism] o CONJUNCT2 o
    GEN_REWRITE_RULE I [module_epimorphism]) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(M1:B group#(A->B->B)))
         ==> (u:B->C) x IN group_carrier(FST(M2:C group#(A->C->C)))) /\
    (!y. y IN group_carrier(FST M2)
         ==> (v:C->D) y IN group_carrier(FST(M3:D group#(A->D->D)))) /\
    (!y. y IN group_carrier(FST M2) ==> (u':C->B) y IN group_carrier(FST M1))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `module r (M3:D group#(A->D->D))` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`; `v:C->D`]
     MODULE_EPIMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `module r (M1:B group#(A->B->B))` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `M2:C group#(A->C->C)`; `M1:B group#(A->B->B)`; `u':C->B`]
     MODULE_EPIMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[module_epimorphism; group_epimorphism] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `x:B` THEN
      EQ_TAC THENL
       [STRIP_TAC THEN ASM_SIMP_TAC[];
        DISCH_TAC THEN EXISTS_TAC `(u:B->C) x` THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r (hom_module r (M3,N),hom_module r (M2,N))
      (\f:D->E. RESTRICTION (group_carrier(FST(M2:C group#(A->C->C))))
                            (f o (v:C->D)))`
   (LABEL_TAC "pv")
  THENL [MATCH_MP_TAC hom_pre THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r (hom_module r (M2,N),hom_module r (M1,N))
      (\f:C->E. RESTRICTION (group_carrier(FST(M1:B group#(A->B->B))))
                            (f o (u:B->C)))`
   (LABEL_TAC "pu")
  THENL [MATCH_MP_TAC hom_pre THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[short_exact_module_sequence; module_monomorphism;
              module_exactness; module_epimorphism; group_monomorphism;
              group_epimorphism] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "pv" (fun th -> REWRITE_TAC
   [MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th]) THEN
  USE_THEN "pu" (fun th -> REWRITE_TAC
   [MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th]) THEN
  REWRITE_TAC[group_image; group_kernel; hom_id] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[carrier; IN_ELIM_THM; RESTRICTION_EXTENSION; o_THM] THEN
    MAP_EVERY X_GEN_TAC [`f:D->E`; `f':D->E`] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(M3:D group#(A->D->D)))` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:D` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(z:D) IN IMAGE (v:C->D) (group_carrier(FST(M2:C group#(A->C->C))))`
    MP_TAC THENL
     [USE_THEN "vsurj" SUBST1_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:C`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      ASM_SIMP_TAC[]];
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `g:C->E` THEN ASM_SIMP_TAC[carrier; IN_ELIM_THM] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `f:D->E`
       (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RESTRICTION] THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `M3:D group#(A->D->D)` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[RESTRICTION_EXTENSION; o_THM] THEN
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RESTRICTION; o_THM] THEN
        SUBGOAL_THEN
         `(u:B->C) x IN IMAGE u (group_carrier(FST(M1:B group#(A->B->B))))`
        MP_TAC THENL
         [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
          USE_THEN "ik" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
          DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
          MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN
          MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
          EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]]];
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`r:A ring`; `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`;
        `N:E group#(A->E->E)`; `v:C->D`; `g:C->E`]
       MODULE_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[group_kernel; SUBSET; IN_ELIM_THM] THEN
        X_GEN_TAC `y:C` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `(y:C) IN IMAGE (u:B->C) (group_carrier(FST(M1:B group#(A->B->B))))`
        MP_TAC THENL
         [USE_THEN "ik" SUBST1_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
          REWRITE_TAC[IN_IMAGE] THEN
          DISCH_THEN(X_CHOOSE_THEN `x:B`
           (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o
            GEN_REWRITE_RULE I [RESTRICTION_EXTENSION]) THEN
          ASM_REWRITE_TAC[o_THM]];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `h:D->E` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `RESTRICTION (group_carrier(FST(M3:D group#(A->D->D)))) (h:D->E)` THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RESTRICTION] THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN
      EXISTS_TAC `group_carrier(FST(M2:C group#(A->C->C)))` THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; o_THM]];
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      USE_THEN "pu" (MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      REWRITE_TAC[];
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `h:B->E` THEN
      ASM_SIMP_TAC[carrier; IN_ELIM_THM; IN_IMAGE] THEN STRIP_TAC THEN
      EXISTS_TAC
       `RESTRICTION (group_carrier(FST(M2:C group#(A->C->C))))
                    ((h:B->E) o (u':C->B))` THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RESTRICTION] THEN CONJ_TAC THENL
       [MATCH_MP_TAC EXTENSIONAL_EQ THEN
        EXISTS_TAC `group_carrier(FST(M1:B group#(A->B->B)))` THEN
        ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RESTRICTION; o_THM];
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `M1:B group#(A->B->B)` THEN ASM_REWRITE_TAC[]]]]);;

(* Hom(V,-) takes short exact sequences to short exact sequences when V has  *)
(* a basis: a homomorphism out of V lifts along the epimorphism v.           *)
let HOM_MODULE_SHORT_EXACT_FREE = prove
 (`!r (V:C group#(A->C->C)) (M1:B group#(A->B->B)) (M2:D group#(A->D->D))
       (M3:E group#(A->E->E)) u v.
        module r V /\ (?b. module_basis r V b) /\
        module r M1 /\ module r M2 /\
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> short_exact_module_sequence r
             (hom_module r (V,M1),hom_module r (V,M2),hom_module r (V,M3))
             ((\f. RESTRICTION (group_carrier(FST V)) (u o f)),
              (\f. RESTRICTION (group_carrier(FST V)) (v o f)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[short_exact_module_sequence] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_TAC `b:C->bool`) STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `V:C group#(A->C->C)`; `M1:B group#(A->B->B)`;
    `M2:D group#(A->D->D)`; `M3:E group#(A->E->E)`; `u:B->D`; `v:D->E`]
   HOM_MODULE_LEFT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] THEN
    MP_TAC(CONJUNCT1(CONJUNCT2
     (GEN_REWRITE_RULE I [module_exactness] (CONJUNCT2 th))))) THEN
  REWRITE_TAC[module_epimorphism; GROUP_EPIMORPHISM_ALT; group_image] THEN
  DISCH_THEN(fun th -> REWRITE_TAC
   [th; MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th]) THEN
  SUBGOAL_THEN `module r (M3:E group#(A->E->E))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[group_epimorphism] o
    GEN_REWRITE_RULE I [module_epimorphism]) THEN
  ASM_SIMP_TAC[HOM_MODULE; SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `h:C->E` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `V:C group#(A->C->C)`; `b:C->bool`; `M2:D group#(A->D->D)`;
    `M3:E group#(A->E->E)`; `v:D->E`; `h:C->E`]
   MODULE_BASIS_HOMOMORPHISM_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:C->D` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `RESTRICTION (group_carrier(FST(V:C group#(A->C->C)))) (f0:C->D)` THEN
  ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL;
               MODULE_HOMOMORPHISM_RESTRICTION] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `group_carrier(FST(V:C group#(A->C->C)))` THEN
  ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* The dual module, Hom_r(M,r). Its elements are the functionals: the        *)
(* extensional homomorphisms into r as a module over itself.                 *)
(* ------------------------------------------------------------------------- *)

let dual_module = new_definition
 `dual_module (r:A ring) (M:B group#(A->B->B)) =
        hom_module r (M,ring_module r)`;;

let DUAL_MODULE_PAIR = prove
 (`!r G (e:A->B->B).
        dual_module r (G,e) = hom_module r ((G,e),ring_module r)`,
  REWRITE_TAC[dual_module]);;

let MODULE_DUAL_MODULE = prove
 (`!r (M:B group#(A->B->B)). module r M ==> module r (dual_module r M)`,
  SIMP_TAC[dual_module; MODULE_HOM_MODULE; MODULE_RING_MODULE]);;

let DUAL_MODULE = prove
 (`(!r (M:B group#(A->B->B)).
        module r M
        ==> group_carrier(FST(dual_module r M)) =
            {f | f IN EXTENSIONAL (group_carrier(FST M)) /\
                 module_homomorphism r (M,ring_module r) f}) /\
   (!r (M:B group#(A->B->B)).
        group_id(FST(dual_module r M)) =
        RESTRICTION (group_carrier(FST M)) (\x. ring_0 r)) /\
   (!r (M:B group#(A->B->B)).
        group_inv(FST(dual_module r M)) =
        \f. RESTRICTION (group_carrier(FST M)) (\x. ring_neg r (f x))) /\
   (!r (M:B group#(A->B->B)).
        group_mul(FST(dual_module r M)) =
        \f g. RESTRICTION (group_carrier(FST M))
                          (\x. ring_add r (f x) (g x))) /\
   (!r (M:B group#(A->B->B)).
        SND(dual_module r M) =
        \a f. RESTRICTION (group_carrier(FST M)) (\x. ring_mul r a (f x)))`,
  REWRITE_TAC[dual_module] THEN
  SIMP_TAC[HOM_MODULE; MODULE_RING_MODULE; RING_MODULE]);;

(* The dual module and its components in one theorem, to be instantiated at  *)
(* a given module M.                                                         *)
let DUAL_MODULE_CLAUSES = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> module r (dual_module r M) /\
            group_carrier(FST(dual_module r M)) =
            {f | f IN EXTENSIONAL (group_carrier(FST M)) /\
                 module_homomorphism r (M,ring_module r) f} /\
            group_id(FST(dual_module r M)) =
            RESTRICTION (group_carrier(FST M)) (\x. ring_0 r) /\
            group_inv(FST(dual_module r M)) =
            (\f. RESTRICTION (group_carrier(FST M))
                             (\x. ring_neg r (f x))) /\
            group_mul(FST(dual_module r M)) =
            (\f g. RESTRICTION (group_carrier(FST M))
                               (\x. ring_add r (f x) (g x))) /\
            SND(dual_module r M) =
            (\a f. RESTRICTION (group_carrier(FST M))
                               (\x. ring_mul r a (f x)))`,
  SIMP_TAC[MODULE_DUAL_MODULE; DUAL_MODULE]);;

let IN_DUAL_MODULE = prove
 (`!r (M:B group#(A->B->B)) f.
        module r M
        ==> (f IN group_carrier(FST(dual_module r M)) <=>
             f IN EXTENSIONAL (group_carrier(FST M)) /\
             (!x. x IN group_carrier(FST M) ==> f x IN ring_carrier r) /\
             (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                    ==> f(group_mul (FST M) x y) = ring_add r (f x) (f y)) /\
             (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                    ==> f(SND M a x) = ring_mul r a (f x)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DUAL_MODULE; IN_ELIM_THM] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; ring_module; RING_ADDITIVE_GROUP; FST; SND] THEN
  REWRITE_TAC[CONJ_ASSOC]);;

let IN_DUAL_MODULE_HOMOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) f.
        module r M /\ f IN group_carrier(FST(dual_module r M))
        ==> module_homomorphism r (M,ring_module r) f`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[DUAL_MODULE; IN_ELIM_THM]);;

let DUAL_MODULE_APPLY = prove
 (`!r (M:B group#(A->B->B)) f g a x.
        x IN group_carrier(FST M)
        ==> group_id(FST(dual_module r M)) x = ring_0 r /\
            group_mul(FST(dual_module r M)) f g x = ring_add r (f x) (g x) /\
            SND(dual_module r M) a f x = ring_mul r a (f x)`,
  SIMP_TAC[DUAL_MODULE; RESTRICTION_DEFINED]);;

(* A finite linear combination of functionals is applied to an element term  *)
(* by term.                                                                  *)
let DUAL_MODULE_GROUP_SUM_APPLY = prove
 (`!r (M:B group#(A->B->B)) (c:K->A) f tt x.
        module r M /\ FINITE tt /\
        (!t. t IN tt
             ==> f t IN group_carrier(FST(dual_module r M)) /\
                 c t IN ring_carrier r) /\
        x IN group_carrier(FST M)
        ==> group_sum (FST(dual_module r M)) tt
              (\t. SND(dual_module r M) (c t) (f t)) x =
            ring_sum r tt (\t. ring_mul r (c t) (f t x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module r (dual_module r (M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_DUAL_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(dual_module r (M:B group#(A->B->B)))`;
    `ring_additive_group (r:A ring)`;
    `\g:B->A. g x`; `tt:K->bool`;
    `\t:K. SND(dual_module r (M:B group#(A->B->B))) (c t) (f t)`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `FST(dual_module r (M:B group#(A->B->B)))`;
                     `SND(dual_module r (M:B group#(A->B->B)))`]
        MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_REWRITE_TAC[PAIR];
      REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP];
      REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
                  FORALL_IN_IMAGE] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `g:B->A` THEN ASM_SIMP_TAC[DUAL_MODULE] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
          check (fun th -> rand(concl th) = `g:B->A`)) THEN
        ASM_SIMP_TAC[RING_MODULE; RING_ADDITIVE_GROUP];
        REWRITE_TAC[DUAL_MODULE] THEN ASM_SIMP_TAC[RESTRICTION]];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `tt:K->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      X_GEN_TAC `t:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(MATCH_MP MODULE_SMUL_GEN
        (ASSUME `module r (dual_module r (M:B group#(A->B->B)))`)) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC(TAUT `q /\ p ==> p /\ q`) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `c:K->A`)) (concl th) &&
        is_forall (concl th))) THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[DUAL_MODULE; RESTRICTION]]);;

let DUAL_MODULE_SOURCE_EQ = prove
 (`!r (M:B group#(A->B->B)) M'.
        FST M' = FST M /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
               ==> SND M' a x = SND M a x)
        ==> dual_module r M' = dual_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`;
                       `G':B group`; `e':A->B->B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  REWRITE_TAC[dual_module; ring_module; hom_module; PAIR_EQ] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `f:B->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`;
                 `(G:B group,(e':A->B->B))`;
                 `(ring_additive_group r,ring_mul(r:A ring))`; `f:B->A`]
    MODULE_HOMOMORPHISM_SOURCE_EQ) THEN
  ASM_SIMP_TAC[FST; SND]);;

let MODULE_HOMOMORPHISM_DUAL_EVAL = prove
 (`!r (M:B group#(A->B->B)) u.
        module r M /\ u IN group_carrier(FST M)
        ==> module_homomorphism r (dual_module r M,ring_module r) (\f. f u)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; ring_module; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[DUAL_MODULE_APPLY] THEN
  X_GEN_TAC `f:B->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `f:B->A`]
    IN_DUAL_MODULE) THEN
  ASM_SIMP_TAC[]);;

let FINITE_DUAL_MODULE_FIELD = prove
 (`!(r:A ring) (M:B group#(A->B->B)).
     field r /\ module r M /\ FINITE(group_carrier(FST M))
     ==> FINITE(group_carrier(FST(dual_module r M)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `FINITE(ring_carrier(r:A ring))` THENL
   [REWRITE_TAC[dual_module] THEN MATCH_MP_TAC FINITE_HOM_MODULE THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; FST] THEN
    ASM_REWRITE_TAC[FST_RING_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier G = {group_id G:B}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `x:B` THEN
    EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID]]
    THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~FINITE(ring_carrier(r:A ring))` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{a | a IN ring_carrier r /\ (e:A->B->B) a x IN group_carrier G}` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`\a:A. (e:A->B->B) a x`; `group_carrier G:B->bool`;
                     `ring_carrier r:A->bool`] FINITE_IMAGE_INJ_GENERAL) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(e:A->B->B) b x IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[MODULE_SMUL]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                     `ring_sub r a b:A`; `x:B`] FIELD_MODULE_SMUL_EQ_ID) THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0; MODULE_SUB_SMUL; GROUP_DIV_REFL];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[MODULE_SMUL]];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{RESTRICTION (group_carrier G) (\x:B. ring_0 (r:A ring))}` THEN
  REWRITE_TAC[FINITE_SING] THEN
  ASM_SIMP_TAC[DUAL_MODULE; FST; SUBSET; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `f:B->A` THEN STRIP_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `{group_id G:B}` THEN
  ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; IN_SING; FORALL_UNWIND_THM2;
                  RESTRICTION] THEN
  UNDISCH_TAC
   `module_homomorphism r ((G:B group,e:A->B->B),ring_module r) (f:B->A)` THEN
  REWRITE_TAC[module_homomorphism; ring_module; group_homomorphism] THEN
  SIMP_TAC[RING_ADDITIVE_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Transposes. dual_module_map M f sends a functional ph on N to ph o f,     *)
(* restricted to M: for a homomorphism f from M to N it is a homomorphism    *)
(* from the dual of N to the dual of M. It respects identities and           *)
(* composition, so that the transpose of an isomorphism is an isomorphism,   *)
(* and the transpose of a map onto N is injective.                           *)
(* ------------------------------------------------------------------------- *)

let dual_module_map = new_definition
 `dual_module_map (M:B group#(A->B->B)) (f:B->C) =
        \ph:C->A. RESTRICTION (group_carrier(FST M)) (\x. ph(f x))`;;

let DUAL_MODULE_MAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\ module_homomorphism r (M,N) f
        ==> module_homomorphism r (dual_module r N,dual_module r M)
                                  (dual_module_map M f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:B group#(A->B->B)))
        ==> (f:B->C) x IN group_carrier(FST(N:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`]
    DUAL_MODULE_CLAUSES) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
    DUAL_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [module_homomorphism] THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                  dual_module_map] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `ph:C->A` THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RESTRICTION] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `N:C group#(A->C->C)` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED];
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED]]);;

let DUAL_MODULE_MAP_ID = prove
 (`!r (M:B group#(A->B->B)) ph.
        ph IN group_carrier(FST(dual_module r M))
        ==> dual_module_map M (\x. x) ph = ph`,
  REWRITE_TAC[dual_module; hom_module; module_on; product_module] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[SUBSET] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET)) THEN
  REWRITE_TAC[PRODUCT_GROUP; cartesian_product; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[dual_module_map; ETA_AX] THEN
  SIMP_TAC[RESTRICTION_FIXPOINT; IN]);;

let DUAL_MODULE_MAP_COMPOSE = prove
 (`!(M:B group#(A->B->B)) (N:C group#(A->C->C)) (f:B->C) (g:C->D)
    (ph:D->A).
        (!x. x IN group_carrier(FST M) ==> f x IN group_carrier(FST N))
        ==> dual_module_map M (g o f) ph =
            dual_module_map M f (dual_module_map N g ph)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dual_module_map; o_THM] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[RESTRICTION_DEFINED]);;

let DUAL_MODULE_MAP_INJECTIVE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (u:B->C) ph1 ph2.
        IMAGE u (group_carrier(FST M)) = group_carrier(FST N) /\
        ph1 IN group_carrier(FST(dual_module r N)) /\
        ph2 IN group_carrier(FST(dual_module r N)) /\
        dual_module_map M u ph1 = dual_module_map M u ph2
        ==> ph1 = ph2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `group_carrier(FST(N:C group#(A->C->C)))` THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(dual_module r (N:C group#(A->C->C))))
        ==> w IN EXTENSIONAL (group_carrier(FST N))`
  (fun th -> ASM_SIMP_TAC[th]) THENL
   [REWRITE_TAC[dual_module; hom_module; module_on; product_module] THEN
    GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP
     (REWRITE_RULE[SUBSET] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET)) THEN
    REWRITE_TAC[PRODUCT_GROUP; cartesian_product; IN_ELIM_THM] THEN
    SIMP_TAC[IN];
    ALL_TAC] THEN
  X_GEN_TAC `y:C` THEN DISCH_TAC THEN
  UNDISCH_TAC `IMAGE (u:B->C) (group_carrier(FST(M:B group#(A->B->B)))) =
               group_carrier(FST(N:C group#(A->C->C)))` THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `y:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `x:B` o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "dual_module_map"
                             with Failure _ -> false)) (concl th))) THEN
  ASM_REWRITE_TAC[dual_module_map; RESTRICTION]);;

let MODULE_ISOMORPHISM_DUAL_MODULE_MAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module_isomorphism r (M,N) f
        ==> module_isomorphism r (dual_module r N,dual_module r M)
                                 (dual_module_map M f)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->C`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `module r (H:C group,e':A->C->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_EPIMORPHIC_IMAGE; MODULE_ISOMORPHISM_IMP_EPIMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                 `e':A->C->C`; `f:B->C`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (f:B->C) x IN group_carrier H) /\
    (!y. y IN group_carrier H ==> (g:C->B) y IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `module_isomorphism (r:A ring)
                  ((G,(e:A->B->B)),(H,(e':A->C->C))) (f:B->C)` THEN
    UNDISCH_TAC `module_isomorphism (r:A ring)
                  ((H,(e':A->C->C)),(G,(e:A->B->B))) (g:C->B)` THEN
    REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(CONJUNCTS_THEN
     (MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM)) THEN
    REWRITE_TAC[module_homomorphism;
                group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `dual_module r (H:C group,(e':A->C->C))`;
                 `dual_module r (G:B group,(e:A->B->B))`;
                 `dual_module_map (G:B group,(e:A->B->B)) (f:B->C)`;
                 `dual_module_map (H:C group,(e':A->C->C)) (g:C->B)`]
    MODULE_ISOMORPHISMS_IMP_ISOMORPHISM) THEN
  REWRITE_TAC[module_isomorphisms] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[DUAL_MODULE_MAP; MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`]
    DUAL_MODULE_CLAUSES) THEN
  MP_TAC(ISPECL [`r:A ring`; `(H:C group,(e':A->C->C))`]
    DUAL_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_ELIM_THM; dual_module_map] THEN CONJ_TAC THENL
   [X_GEN_TAC `ph:C->A` THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier(H:C group)` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION_DEFINED];
    X_GEN_TAC `ph:B->A` THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier(G:B group)` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION_DEFINED]]);;

(* ------------------------------------------------------------------------- *)
(* Dual bases and biduality. For finite k, a functional on free_module r k   *)
(* is determined by its values on the basis, and all values occur: the dual  *)
(* of free_module r k is free_module r k again, and so a finite free module  *)
(* is isomorphic to its dual. dual_module_eval r M sends x to the evaluation *)
(* at x, a functional on the dual of M: it is a homomorphism from M to its   *)
(* double dual, natural in M, and an isomorphism when M is finite free.      *)
(* ------------------------------------------------------------------------- *)

(* The two isomorphisms between free_module r k and its dual, for finite k:  *)
(* a functional f goes to the family of its values on the basis, and a       *)
(* family x to the functional y |-> sum of y i times x i.                    *)
let MODULE_ISOMORPHISM_DUAL_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool).
        FINITE k
        ==> module_isomorphism r
             (dual_module r (free_module r k),free_module r k)
             (\f. RESTRICTION k (\i. f(free_module_basis r k i))) /\
            module_isomorphism r
             (free_module r k,dual_module r (free_module r k))
             (\x. RESTRICTION (group_carrier(FST(free_module r k)))
                    (\y. group_sum (ring_additive_group r) k
                           (\i. ring_mul r (y i) (x i))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`]
    DUAL_MODULE_CLAUSES) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_FROM_INVERSE THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC I [module_homomorphism] THEN
    SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; IN_DUAL_MODULE;
             MODULE_FREE_MODULE] THEN
    ASM_REWRITE_TAC[CONJUNCT2 FREE_MODULE] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `f:(K->A)->A` THEN STRIP_TAC THEN
      REWRITE_TAC[CONJUNCT1 FREE_MODULE; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `k:K->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      MAP_EVERY X_GEN_TAC [`f:(K->A)->A`; `g:(K->A)->A`] THEN STRIP_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED; FREE_MODULE_BASIS_IN_FREE_MODULE];
      MAP_EVERY X_GEN_TAC [`a:A`; `f:(K->A)->A`] THEN STRIP_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED; FREE_MODULE_BASIS_IN_FREE_MODULE]];
    X_GEN_TAC `y:K->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `y IN EXTENSIONAL k /\ !i. i IN k ==> (y:K->A) i IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(y:K->A) IN group_carrier(FST(free_module r k))` THEN
      REWRITE_TAC[CONJUNCT1 FREE_MODULE;
                  IN_ELIM_THM] THEN SIMP_TAC[IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `ring_additive_group r:A group`;
                   `ring_mul r:A->A->A`; `y:K->A`]
      MODULE_HOMOMORPHISM_FREE_MODULE) THEN
    ASM_REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE;
                    RING_ADDITIVE_GROUP] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
      SIMP_TAC[MODULE_HOMOMORPHISM_RESTRICTION; MODULE_FREE_MODULE] THEN
      ASM_REWRITE_TAC[ring_module];
      MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `k:K->bool` THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
      MATCH_MP_TAC GROUP_SUM_FREE_MODULE_BASIS THEN
      ASM_REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE;
                      RING_ADDITIVE_GROUP]];
    X_GEN_TAC `f:(K->A)->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(free_module (r:A ring) (k:K->bool)))` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `z:K->A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `ring_additive_group r:A group`;
                   `ring_mul r:A->A->A`; `f:(K->A)->A`; `z:K->A`]
      MODULE_HOMOMORPHISM_FREE_MODULE_EXPANSION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE] THEN
      ASM_REWRITE_TAC[GSYM ring_module];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[RESTRICTION_DEFINED]]);;

let DUAL_FREE_MODULE_EXPANSION = prove
 (`!(r:A ring) (k:K->bool) f x.
        f IN group_carrier(FST(dual_module r (free_module r k))) /\
        x IN group_carrier(FST(free_module r k))
        ==> f x = group_sum (ring_additive_group r) k
                   (\i. ring_mul r (x i) (f(free_module_basis r k i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `ring_additive_group r:A group`;
                 `ring_mul r:A->A->A`; `f:(K->A)->A`; `x:K->A`]
    MODULE_HOMOMORPHISM_FREE_MODULE_EXPANSION) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  UNDISCH_TAC
   `f IN group_carrier(FST(dual_module (r:A ring)
                                (free_module r (k:K->bool))))` THEN
  SIMP_TAC[DUAL_MODULE; MODULE_FREE_MODULE; IN_ELIM_THM]);;

(* If the functionals t in a finite set tt have dual elements x t, with      *)
(* t'(x t) = 1 for t' = t and 0 otherwise, then a functional l in the span   *)
(* of tt is the sum of the l(x t) times t.                                   *)
let DUAL_MODULE_SPAN_EXPANSION = prove
 (`!k (M:B group#(A->B->B)) tt (x:(B->A)->B) l y.
        module k M /\ FINITE tt /\
        tt SUBSET group_carrier(FST(dual_module k M)) /\
        (!t. t IN tt ==> x t IN group_carrier(FST M)) /\
        (!t t'. t IN tt /\ t' IN tt
                ==> t' (x t) = if t' = t then ring_1 k else ring_0 k) /\
        l IN module_span k (dual_module k M) tt /\ y IN group_carrier(FST M)
        ==> l y = ring_sum k tt (\t. ring_mul k (l (x t)) (t y))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module k (dual_module k (M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_DUAL_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(FST(dual_module k (M:B group#(A->B->B))))
        ==> !z. z IN group_carrier(FST M) ==> f z IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(MATCH_MP (CONJUNCT1 DUAL_MODULE)
      (ASSUME `module k (M:B group#(A->B->B))`)) THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; IN_ELIM_THM])) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      CONJUNCT2 o check (fun th -> is_conj(concl th) &&
        rand(concl th) =
          `module_homomorphism k (M:B group#(A->B->B),ring_module k) f`)) THEN
    ASM_SIMP_TAC[RING_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span k (dual_module k (M:B group#(A->B->B))) tt SUBSET
    {f | f IN group_carrier(FST(dual_module k M)) /\
         (\f:B->A. f y) f =
         (\f:B->A. ring_sum k tt
          (\t. ring_mul k (f ((x:(B->A)->B) t)) (t y))) f}`
  MP_TAC THENL
   [ALL_TAC; ASM SET_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(dual_module k (M:B group#(A->B->B)))`;
                 `SND(dual_module k (M:B group#(A->B->B)))`; `tt:(B->A)->bool`;
                 `{f | f IN group_carrier(FST(dual_module k
                                              (M:B group#(A->B->B)))) /\
                       (\f:B->A. f y) f =
                       (\f:B->A. ring_sum k tt
                          (\t. ring_mul k (f ((x:(B->A)->B) t)) (t y))) f}`]
    MODULE_SPAN_MINIMAL) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC) THENL
  [MP_TAC(ISPECL [`k:A ring`; `dual_module k (M:B group#(A->B->B))`;
                  `ring_module (k:A ring)`;
                 `\f:B->A. f y`;
                 `\f:B->A. ring_sum k tt
                    (\t. ring_mul k (f ((x:(B->A)->B) t)) (t y))`]
    SUBMODULE_EQUALIZER) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; module_homomorphism;
                  GROUP_HOMOMORPHISM;
                  RING_MODULE; RING_ADDITIVE_GROUP; SUBSET;
                  FORALL_IN_IMAGE] THEN
  SUBGOAL_THEN `!t:B->A. t IN tt ==> t IN
                group_carrier(FST(dual_module k (M:B group#(A->B->B))))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[DUAL_MODULE_APPLY; RING_SUM] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_ADD_RDISTRIB THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `\t:B->A. ring_mul k (x' ((x:(B->A)->B) t)) (t y)`;
                   `a:A`; `tt:(B->A)->bool`] RING_SUM_LMUL) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN ASM_SIMP_TAC[]];
   REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `t0:B->A` THEN
   STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
    `ring_sum k tt (\t:B->A. if t0 = t then t y else ring_0 k)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_SUM_DELTA_GEN] THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:B->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:B->A) IN
                  group_carrier(FST(dual_module k (M:B group#(A->B->B))))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO]]]);;

let ISOMORPHIC_DUAL_MODULE_FINITE_BASIS = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ finite_free_module r M
        ==> isomorphic_module r (M,dual_module r M)`,
  REWRITE_TAC[finite_free_module; isomorphic_module] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `u = \c:B->A. group_sum (FST(M:B group#(A->B->B))) b
                           (\x. SND M (c x) x)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (b:B->bool)`;
                 `M:B group#(A->B->B)`; `u:(B->A)->B`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B->B->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `b:B->bool`]
    MODULE_ISOMORPHISM_DUAL_FREE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC
   `dual_module_map (M:B group#(A->B->B)) (v:B->B->A) o
    (\x. RESTRICTION (group_carrier(FST(free_module (r:A ring) (b:B->bool))))
           (\y. group_sum (ring_additive_group r) b
                  (\i. ring_mul r (y i) (x i)))) o v` THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`;
    `dual_module r (free_module (r:A ring) (b:B->bool))`;
    `dual_module r (M:B group#(A->B->B))`;
    `(\x. RESTRICTION (group_carrier(FST(free_module (r:A ring) (b:B->bool))))
           (\y. group_sum (ring_additive_group r) b
                  (\i. ring_mul r (y i) (x i)))) o (v:B->B->A)`;
    `dual_module_map (M:B group#(A->B->B)) (v:B->B->A)`]
   MODULE_ISOMORPHISM_COMPOSE) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `free_module (r:A ring) (b:B->bool)` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_ISOMORPHISM_DUAL_MODULE_MAP THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE]]);;

let FINITE_FREE_MODULE_DUAL_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ finite_free_module r M
        ==> finite_free_module r (dual_module r M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `dual_module r (M:B group#(A->B->B))`]
   ISOMORPHIC_MODULE_FINITE_FREENESS) THEN
  ASM_SIMP_TAC[ISOMORPHIC_DUAL_MODULE_FINITE_BASIS]);;

let dual_module_eval = new_definition
 `dual_module_eval r (M:B group#(A->B->B)) =
        \x:B. RESTRICTION (group_carrier(FST(dual_module r M))) (\f. f x)`;;

let DUAL_MODULE_EVAL = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> module_homomorphism r (M,dual_module r (dual_module r M))
                                  (dual_module_eval r M)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_DUAL_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] DUAL_MODULE_APPLY) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!f:B->A. f IN group_carrier(FST(dual_module r M))
             ==> (!x. x IN group_carrier(FST M) ==> f x IN ring_carrier r) /\
                 (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                        ==> f(group_mul (FST M) x y) =
                            ring_add r (f x) (f y)) /\
                 (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                        ==> f(SND M a x) = ring_mul r a (f x))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IN_DUAL_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `dual_module r (M:B group#(A->B->B))`]
    MODULE_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [module_homomorphism] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
              dual_module_eval] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `dual_module r (M:B group#(A->B->B))`;
       `RESTRICTION (group_carrier(FST(dual_module r M)))
          (\f:B->A. f x)`] IN_DUAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; GROUP_MUL];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `dual_module r (M:B group#(A->B->B))`]
      DUAL_MODULE_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; GROUP_MUL];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `dual_module r (M:B group#(A->B->B))`]
      DUAL_MODULE_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; MODULE_SMUL_GEN]]);;

let NATURALITY_DUAL_MODULE_EVAL = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f x.
        module r M /\ module r N /\ module_homomorphism r (M,N) f /\
        x IN group_carrier(FST M)
        ==> dual_module_map (dual_module r N) (dual_module_map M f)
              (dual_module_eval r M x) =
            dual_module_eval r N (f x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[dual_module_eval; RESTRICTION_EXTENSION] THEN
  REWRITE_TAC[dual_module_map; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:C->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `f:B->C`] DUAL_MODULE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
              dual_module_map] THEN
  DISCH_THEN(MP_TAC o SPEC `g:C->A` o CONJUNCT1) THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED]);;

let MODULE_ISOMORPHISM_DUAL_MODULE_EVAL_FREE = prove
 (`!(r:A ring) (k:K->bool).
        FINITE k
        ==> module_isomorphism r
             (free_module r k,dual_module r (dual_module r (free_module r k)))
             (dual_module_eval r (free_module r k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`]
    MODULE_ISOMORPHISM_DUAL_FREE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `D = \f:(K->A)->A. RESTRICTION k (\i. f(free_module_basis r k i))` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
    `dual_module r (dual_module r (free_module (r:A ring) (k:K->bool)))`;
    `dual_module r (free_module (r:A ring) (k:K->bool))`;
    `dual_module_eval r (free_module (r:A ring) (k:K->bool))`;
    `D:((K->A)->A)->K->A`;
    `dual_module_map (dual_module r (free_module (r:A ring) (k:K->bool)))
                     (D:((K->A)->A)->K->A)`]
   MODULE_ISOMORPHISM_CANCEL_RIGHT) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_DUAL_MODULE;
               MODULE_ISOMORPHISM_DUAL_MODULE_MAP] THEN
  X_GEN_TAC `f:(K->A)->A` THEN DISCH_TAC THEN
  REWRITE_TAC[dual_module_eval; dual_module_map; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:(K->A)->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier(FST(dual_module r (free_module r k)))
        ==> (D:((K->A)->A)->K->A) h IN group_carrier(FST(free_module r k)) /\
            !i. i IN k ==> D h i = h(free_module_basis r k i) /\
                           h(free_module_basis r k i) IN ring_carrier r`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:(K->A)->A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `module_isomorphism r
       (dual_module r (free_module r k),free_module (r:A ring) (k:K->bool))
       (D:((K->A)->A)->K->A)` THEN
      DISCH_THEN(MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN EXPAND_TAC "D" THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
      MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                     `h:(K->A)->A`] IN_DUAL_MODULE) THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
      DISCH_THEN(MP_TAC o SPEC `free_module_basis (r:A ring) (k:K->bool) i` o
        CONJUNCT1 o CONJUNCT2) THEN
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(MATCH_MP th (ASSUME
     `f IN group_carrier(FST(dual_module (r:A ring)
                              (free_module r (k:K->bool))))`)) THEN
    MP_TAC(MATCH_MP th (ASSUME
     `g IN group_carrier(FST(dual_module (r:A ring)
                              (free_module r (k:K->bool))))`))) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `g:(K->A)->A`;
                 `(D:((K->A)->A)->K->A) f`] DUAL_FREE_MODULE_EXPANSION) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `f:(K->A)->A`;
                 `(D:((K->A)->A)->K->A) g`] DUAL_FREE_MODULE_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]);;

let MODULE_ISOMORPHISM_DUAL_MODULE_EVAL = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ finite_free_module r M
        ==> module_isomorphism r (M,dual_module r (dual_module r M))
                                 (dual_module_eval r M)`,
  REWRITE_TAC[finite_free_module] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `u = \c:B->A. group_sum (FST(M:B group#(A->B->B))) b
                           (\x. SND M (c x) x)` THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`;
    `dual_module r (dual_module r (M:B group#(A->B->B)))`;
    `free_module (r:A ring) (b:B->bool)`;
    `dual_module_eval r (M:B group#(A->B->B))`; `u:(B->A)->B`;
    `dual_module_map (dual_module r (M:B group#(A->B->B)))
       (dual_module_map (free_module (r:A ring) (b:B->bool)) (u:(B->A)->B)) o
     dual_module_eval r (free_module (r:A ring) (b:B->bool))`]
   MODULE_ISOMORPHISM_CANCEL_RIGHT) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_DUAL_MODULE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`r:A ring`; `free_module (r:A ring) (b:B->bool)`;
      `dual_module r (dual_module r (free_module (r:A ring) (b:B->bool)))`;
      `dual_module r (dual_module r (M:B group#(A->B->B)))`;
      `dual_module_eval r (free_module (r:A ring) (b:B->bool))`;
      `dual_module_map (dual_module r (M:B group#(A->B->B)))
        (dual_module_map (free_module (r:A ring) (b:B->bool))
                         (u:(B->A)->B))`]
     MODULE_ISOMORPHISM_COMPOSE) THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_DUAL_MODULE_EVAL_FREE] THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_DUAL_MODULE_MAP THEN
    ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_FREE_MODULE] THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_DUAL_MODULE_MAP THEN
    ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_FREE_MODULE];
    X_GEN_TAC `z:B->A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NATURALITY_DUAL_MODULE_EVAL THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]]);;

(* ------------------------------------------------------------------------- *)
(* Noetherian modules: every submodule is finitely generated. The equivalent *)
(* chain conditions are stated as for rings (Atiyah-Macdonald, Introduction  *)
(* to Commutative Algebra). The middle module of a short exact sequence is   *)
(* Noetherian exactly when the outer ones are, so that Noetherian modules    *)
(* are closed under epimorphic images, submodules, quotients, and finite     *)
(* products and direct sums; and r is a Noetherian module over itself        *)
(* exactly when it is a Noetherian ring.                                     *)
(* ------------------------------------------------------------------------- *)

let noetherian_module = new_definition
 `noetherian_module r (M:B group#(A->B->B)) <=>
        !s. submodule r M s
            ==> ?b. FINITE b /\ b SUBSET s /\ module_span r M b = s`;;

let NOETHERIAN_MODULE_PAIR = prove
 (`!r G (e:A->B->B).
        noetherian_module r (G,e) <=>
        !s. submodule r (G,e) s
            ==> ?b. FINITE b /\ b SUBSET s /\ module_span r (G,e) b = s`,
  REWRITE_TAC[noetherian_module]);;

let NOETHERIAN_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (noetherian_module r M <=>
             WF(\s t. submodule r M s /\ submodule r M t /\
                      t PSUBSET s))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> ~q) /\ (p ==> q) ==> (p <=> q)`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[noetherian_module; WF_DCHAIN; NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:B->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `?s:num->B->bool.
        (!n. FINITE(s n) /\ s n SUBSET j) /\
        (!n. module_span r (G,e) (s n) PSUBSET
             module_span r (G,(e:A->B->B)) (s(SUC n)))`
    STRIP_ASSUME_TAC THENL
     [ALL_TAC;
      EXISTS_TAC `\n. module_span r (G,(e:A->B->B)) ((s:num->B->bool) n)` THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN]] THEN
    MATCH_MP_TAC DEPENDENT_CHOICE THEN
    CONJ_TAC THENL [MESON_TAC[EMPTY_SUBSET; FINITE_RULES]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `k:B->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?a:B. a IN j /\ ~(a IN module_span r (G,(e:A->B->B)) k)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `t SUBSET s /\ ~(t = s) ==> ?a:B. a IN s /\ ~(a IN t)`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM SET_TAC[];
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `(a:B) INSERT k` THEN
    ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET; PSUBSET_ALT] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[];
      EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC
       (REWRITE_RULE[SUBSET; IN_INTER] MODULE_SPAN_SUPERSET_GEN) THEN
      REWRITE_TAC[IN_INSERT] THEN
      ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET]];
    REWRITE_TAC[noetherian_module; WF_DCHAIN; FORALL_AND_THM] THEN
    DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num->B->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!m n. m <= n ==> (s:num->B->bool) m SUBSET s n`
    ASSUME_TAC THENL
     [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `UNIONS (IMAGE (s:num->B->bool) (:num))` o
      check (is_forall o concl)) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SUBMODULE_UNIONS_DIRECTED THEN
      REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_IMAGE_2; EXISTS_IN_IMAGE;
                  IN_UNIV; UNION_SUBSET] THEN
      ASM_REWRITE_TAC[IMAGE_EQ_EMPTY; UNIV_NOT_EMPTY] THEN
      ASM_MESON_TAC[LE_CASES; LE_REFL];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`IMAGE (s:num->B->bool) (:num)`; `k:B->bool`]
        FINITE_SUBSET_UNIONS_CHAIN) THEN
    ASM_REWRITE_TAC[EXISTS_IN_IMAGE; FORALL_IN_IMAGE_2; IN_UNIV;
                    IMAGE_EQ_EMPTY; UNIV_NOT_EMPTY; NOT_IMP] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[LE_CASES]; ALL_TAC] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:num->B->bool) (SUC m) SUBSET s(m)`
    MP_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    TRANS_TAC SUBSET_TRANS `UNIONS (IMAGE (s:num->B->bool) (:num))` THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM SET_TAC[]]);;

let NOETHERIAN_MODULE_EQ_ACC = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (noetherian_module r M <=>
             ~(?s. (!n. submodule r M (s n)) /\
                   (!n. s n PSUBSET s(n + 1))))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  SIMP_TAC[NOETHERIAN_MODULE; WF_DCHAIN; ADD1] THEN MESON_TAC[]);;

let NOETHERIAN_MODULE_EQ_MAXIMAL = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (noetherian_module r M <=>
             !u. ~(u = {}) /\ (!s. s IN u ==> submodule r M s)
                 ==> ?k. k IN u /\ !s. s IN u ==> ~(k PSUBSET s))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  SIMP_TAC[NOETHERIAN_MODULE; WF] THEN REPEAT STRIP_TAC THEN
  AP_TERM_TAC THEN ABS_TAC THEN ASM SET_TAC[]);;

let NOETHERIAN_IMP_FINITELY_GENERATED_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ noetherian_module r M
        ==> finitely_generated_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[noetherian_module; finitely_generated_module] THEN
  MESON_TAC[SUBMODULE_CARRIER]);;

let FINITE_IMP_NOETHERIAN_MODULE = prove
 (`!r G (e:A->B->B).
        FINITE(group_carrier G) ==> noetherian_module r (G,e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[noetherian_module] THEN
  X_GEN_TAC `s:B->bool` THEN DISCH_TAC THEN EXISTS_TAC `s:B->bool` THEN
  ASM_SIMP_TAC[MODULE_SPAN_OF_SUBMODULE; SUBSET_REFL] THEN
  ASM_MESON_TAC[FINITE_SUBSET; SUBMODULE_IMP_SUBSET]);;

let NOETHERIAN_RING_MODULE = prove
 (`!r:A ring. noetherian_module r (ring_module r) <=> noetherian_ring r`,
  GEN_TAC THEN
  REWRITE_TAC[ring_module; noetherian_module; noetherian_ring;
              finitely_generated_ideal;
              REWRITE_RULE[ring_module] SUBMODULE_RING_MODULE;
              REWRITE_RULE[ring_module] MODULE_SPAN_RING_MODULE] THEN
  MATCH_MP_TAC(MESON[]
   `(!j:A->bool. P j ==> (Q j <=> R j))
    ==> ((!j. P j ==> Q j) <=> (!j. P j ==> R j))`) THEN
  X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  EQ_TAC THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM SET_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[IDEAL_GENERATED_INC; SUBSET]]);;

let NOETHERIAN_MODULE_EPIMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\
        module_epimorphism r (M,N) f /\
        noetherian_module r M
        ==> noetherian_module r N`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[noetherian_module] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_epimorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  X_GEN_TAC `t:C->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `{x | x IN group_carrier G /\ (f:B->C) x IN t}`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `IMAGE (f:B->C) b` THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `f:B->C`; `b:B->bool`]
        MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  ASM SET_TAC[]);;

let NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_monomorphism r (M,N) f /\
        noetherian_module r N
        ==> noetherian_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[noetherian_module] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_monomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_monomorphism]) THEN
  X_GEN_TAC `s:B->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (f:B->C) s`) THEN ANTS_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN ASM_MESON_TAC[];
    REWRITE_TAC[EXISTS_FINITE_SUBSET_IMAGE]] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:B->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[MODULE_SPAN_PAIR; SUBSET; IN_INTER; IN_INTERS; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `t:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G':C group`; `e':A->C->C`;
                 `IMAGE (f:B->C) c`; `IMAGE (f:B->C) t`]
        MODULE_SPAN_MINIMAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN ASM_MESON_TAC[];
      ASM SET_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBSET o
    check (fun th -> rand(concl th) = `t:B->bool`)) THEN
  ASM SET_TAC[]);;

let ISOMORPHIC_MODULE_NOETHERIANNESS = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        isomorphic_module r (M,N)
        ==> (noetherian_module r M <=> noetherian_module r N)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(?f. module_monomorphism r (M:B group#(A->B->B),N:C group#(A->C->C)) f) /\
    (?g. module_monomorphism r (N,M) g)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ISOMORPHIC_MODULE_SYM; isomorphic_module;
                  MODULE_ISOMORPHISM_IMP_MONOMORPHISM];
    ASM_MESON_TAC[NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE]]);;

let NOETHERIAN_MODULE_SHORT_EXACT_SEQUENCE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) f g.
        module r M /\ module r N /\
        short_exact_module_sequence r (M,N,P) (f,g)
        ==> (noetherian_module r N <=>
             noetherian_module r M /\ noetherian_module r P)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`; `G'':D group`;
    `e'':A->D->D`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[short_exact_module_sequence;
                  NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE;
                  NOETHERIAN_MODULE_EPIMORPHIC_IMAGE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE
   [short_exact_module_sequence; module_exactness; module_monomorphism;
    module_epimorphism; group_monomorphism; group_epimorphism]) THEN
  REWRITE_TAC[noetherian_module] THEN STRIP_TAC THEN
  X_GEN_TAC `s:C->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (g:C->D) s`) THEN ANTS_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN ASM_MESON_TAC[];
    REWRITE_TAC[EXISTS_FINITE_SUBSET_IMAGE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:C->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `{x | x IN group_carrier G /\ (f:B->C) x IN s}`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `IMAGE (f:B->C) c UNION d` THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G':C group`; `e':A->C->C`; `G'':D group`;
                 `e'':A->D->D`; `g:C->D`; `d:C->bool`]
        MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':C group`;
                 `e':A->C->C`; `f:B->C`; `c:B->bool`]
        MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `(p /\ q) /\ (r /\ s ==> t) ==> (p ==> r) ==> (q ==> s) ==> t`) THEN
  CONJ_TAC THENL [ASM SET_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G',e') (IMAGE (f:B->C) c) SUBSET
    module_span r (G',e') (IMAGE f c UNION d) /\
    module_span r (G',e') d SUBSET
    module_span r (G',(e':A->C->C)) (IMAGE f c UNION d) /\
    module_span r (G',e') d SUBSET s`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[]) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(g:C->D) x IN IMAGE g (module_span r (G',(e':A->C->C)) d)`
  MP_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:C) IN s /\ (x:C) IN s /\
                y IN group_carrier G' /\ x IN group_carrier G'`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_div G' x y IN group_kernel (G',G'') (g:C->D)`
  MP_TAC THENL
   [ASM_SIMP_TAC[group_kernel; IN_ELIM_THM; GROUP_DIV] THEN
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV
     (ASSUME `group_homomorphism (G',G'') (g:C->D)`)] THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN ASM SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check ((=) `group_kernel (G',G'') (g:C->D)` o rand o concl)) THEN
  REWRITE_TAC[group_image; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (STRIP_ASSUME_TAC o GSYM)) THEN
  SUBGOAL_THEN `(z:B) IN module_span r (G,(e:A->B->B)) c` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC IN_SUBGROUP_DIV THEN
    ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `x = group_mul G' (group_div G' x y) (y:C)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                 GROUP_MUL_LINV; GROUP_MUL_RID];
    FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o
                MATCH_MP MODULE_SPAN_CLOSED)] THEN
  ASM SET_TAC[]);;

let NOETHERIAN_MODULE_SUBMODULE_QUOTIENT = prove
 (`!r G (e:A->B->B) n.
        module r (G,e) /\ submodule r (G,e) n
        ==> (noetherian_module r (G,e) <=>
             noetherian_module r (subgroup_generated G n,e) /\
             noetherian_module r (quotient_module (G,e) n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    SHORT_EXACT_MODULE_SEQUENCE_SUBMODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`]
    MODULE_QUOTIENT_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[quotient_module] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC NOETHERIAN_MODULE_SHORT_EXACT_SEQUENCE THEN
  ASM_SMT_TAC[]);;

let NOETHERIAN_MODULE_SUBMODULE = prove
 (`!r G (e:A->B->B) s.
        noetherian_module r (G,e)
        ==> noetherian_module r (subgroup_generated G s,e)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC
   (REWRITE_RULE[IMP_CONJ] NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE) THEN
  EXISTS_TAC `\x:B. x` THEN
  REWRITE_TAC[module_monomorphism; module_homomorphism; FST; SND;
              GROUP_MONOMORPHISM_INCLUSION; GROUP_HOMOMORPHISM_INCLUSION]);;

let NOETHERIAN_MODULE_EXACT_MIDDLE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) a b.
        module r M /\ module r N /\
        module_homomorphism r (M,N) a /\ module_homomorphism r (N,P) b /\
        group_kernel (FST N,FST P) b SUBSET group_image (FST M,FST N) a /\
        noetherian_module r M /\ noetherian_module r P
        ==> noetherian_module r N`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `G2:C group`; `e2:A->C->C`;
    `G3:D group`; `e3:A->D->D`; `a:B->C`; `b:C->D`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `submodule (r:A ring) (G2,(e2:A->C->C)) (group_kernel (G2,G3) (b:C->D)) /\
    submodule r (G3,(e3:A->D->D)) (group_image (G2,G3) (b:C->D)) /\
    submodule r (G2,e2) (group_image (G1,G2) (a:B->C))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_GROUP_KERNEL; SUBMODULE_GROUP_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G2 (group_kernel (G2,G3) (b:C->D))) =
    group_kernel (G2,G3) b /\
    group_carrier(subgroup_generated G3 (group_image (G2,G3) (b:C->D))) =
    group_image (G2,G3) b /\
    group_carrier(subgroup_generated G2 (group_image (G1,G2) (a:B->C))) =
    group_image (G1,G2) a`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    FIRST [MATCH_MP_TAC SUBGROUP_GROUP_KERNEL; MATCH_MP_TAC
      SUBGROUP_GROUP_IMAGE] THEN
    ASM_SMT_TAC[module_homomorphism]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[module_on; FST; SND] (ISPECL
   [`r:A ring`; `G2:C group,(e2:A->C->C)`; `G3:D group,(e3:A->D->D)`;
    `group_image (G2,G3) (b:C->D)`; `b:C->D`]
   MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[group_image; SUBSET_REFL]; DISCH_TAC] THEN
  MP_TAC(REWRITE_RULE[module_on; FST; SND] (ISPECL
   [`r:A ring`; `G2:C group,(e2:A->C->C)`;
    `group_kernel (G2,G3) (b:C->D)`]
   MODULE_MONOMORPHISM_INCLUSION)) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subgroup_generated G2 (group_kernel (G2,G3) (b:C->D)),(e2:A->C->C)`;
    `G2:C group,(e2:A->C->C)`;
    `subgroup_generated G3 (group_image (G2,G3) (b:C->D)),(e3:A->D->D)`;
    `\x:C. x`; `b:C->D`] NOETHERIAN_MODULE_SHORT_EXACT_SEQUENCE) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; NOETHERIAN_MODULE_SUBMODULE] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[short_exact_module_sequence; module_exactness] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM CONJ_ASSOC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[module_monomorphism]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[group_image; IMAGE_ID] THEN
      REWRITE_TAC[group_kernel; CONJUNCT2 SUBGROUP_GENERATED];
      ASM_REWRITE_TAC[module_epimorphism; group_epimorphism] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[module_homomorphism]; ALL_TAC] THEN
      REWRITE_TAC[group_image]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE THEN
  MAP_EVERY EXISTS_TAC
   [`subgroup_generated G2 (group_image (G1,G2) (a:B->C)),(e2:A->C->C)`;
    `\x:C. x`] THEN
  CONJ_TAC THENL
   [MP_TAC(REWRITE_RULE[module_on; FST; SND] (ISPECL
     [`r:A ring`;
      `subgroup_generated G2 (group_image (G1,G2) (a:B->C)),(e2:A->C->C)`;
      `group_kernel (G2,G3) (b:C->D)`]
     MODULE_MONOMORPHISM_INCLUSION)) THEN
    ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT];
    ALL_TAC] THEN
  MATCH_MP_TAC NOETHERIAN_MODULE_EPIMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`G1:B group,(e1:A->B->B)`; `a:B->C`] THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE] THEN
  MP_TAC(REWRITE_RULE[module_on; FST; SND] (ISPECL
   [`r:A ring`; `G1:B group,(e1:A->B->B)`; `G2:C group,(e2:A->C->C)`;
    `group_image (G1,G2) (a:B->C)`; `a:B->C`]
   MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[group_image; SUBSET_REFL]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[module_epimorphism; group_epimorphism] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[module_homomorphism];
    REWRITE_TAC[group_image]]);;

let NOETHERIAN_QUOTIENT_MODULE = prove
 (`!r (M:B group#(A->B->B)) n.
        module r M /\ submodule r M n /\ noetherian_module r M
        ==> noetherian_module r (quotient_module M n)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MESON_TAC[NOETHERIAN_MODULE_SUBMODULE_QUOTIENT]);;

let NOETHERIAN_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> (noetherian_module r (prod_module M N) <=>
             noetherian_module r M /\ noetherian_module r N)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `(H:C group,
                  f:A->C->C)`] MODULE_PROD_MODULE) THEN
  ASM_REWRITE_TAC[prod_module] THEN DISCH_TAC THEN
  MATCH_MP_TAC NOETHERIAN_MODULE_SHORT_EXACT_SEQUENCE THEN
  MAP_EVERY EXISTS_TAC [`\x:B. x,group_id H:C`; `SND:B#C->C`] THEN
  ASM_REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE;
                  SHORT_EXACT_SEQUENCE_PROD_GROUP] THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM_SND;
              GROUP_HOMOMORPHISM_PAIRED; GROUP_HOMOMORPHISM_ID;
              GROUP_HOMOMORPHISM_TRIVIAL] THEN
  REWRITE_TAC[PROD_GROUP; FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
  MODULE_ASM_SIMP_TAC[MODULE_SMUL_ID]);;

let NOETHERIAN_MODULE_SUBMODULE_SUM = prove
 (`!r G (e:A->B->B) s t.
        module r (G,e) /\ submodule r (G,e) s /\ submodule r (G,e) t /\
        noetherian_module r (subgroup_generated G s,e) /\
        noetherian_module r (subgroup_generated G t,e)
        ==> noetherian_module r
             (subgroup_generated G (group_setmul G s t),e)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `(prod_group (subgroup_generated G s) (subgroup_generated G t):(B#B)group,
     \a (x,y). (e:A->B->B) a x,e a y)`;
    `(subgroup_generated G (group_setmul G s t):B group,e:A->B->B)`;
    `\(x,y). group_mul G x y:B`] NOETHERIAN_MODULE_EPIMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(subgroup_generated G s:B group,e:A->B->B)`;
                 `(subgroup_generated G t:B group,e:A->B->B)`]
      NOETHERIAN_PROD_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(subgroup_generated G s:B group,e:A->B->B)`;
                 `(subgroup_generated G t:B group,e:A->B->B)`]
      MODULE_PROD_MODULE) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; SUBMODULE_GROUP_SETMUL; prod_module] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `s subgroup_of G /\ t subgroup_of G /\
                group_setmul G s t subgroup_of (G:B group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_GROUP_SETMUL];
    ALL_TAC] THEN
  REWRITE_TAC[module_epimorphism; module_homomorphism] THEN
  ASM_SIMP_TAC[GROUP_EPIMORPHISM_INTO_SUBGROUP_EQ;
               GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    MODULE_IMP_ABELIAN_GROUP) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GROUP_MUL] THEN DISCH_TAC THEN
  REWRITE_TAC[PROD_GROUP; FORALL_PAIR_THM; IN_CROSS] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_setmul; SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
                IN_CROSS; IN_ELIM_THM] THEN MESON_TAC[];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_MUL th)) THEN
    ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
    REWRITE_TAC[group_setmul; EXTENSION; IN_IMAGE; EXISTS_PAIR_THM;
                IN_CROSS; IN_ELIM_THM] THEN MESON_TAC[]]);;

let NOETHERIAN_PRODUCT_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        FINITE k /\ (!i. i IN k ==> module r (M i))
        ==> (noetherian_module r (product_module k M) <=>
             !i. i IN k ==> noetherian_module r (M i))`,
  let lemma = prove
     (`!r k (M:K->B group#(A->B->B)).
          FINITE k /\
          (!i. i IN k ==> module r (M i) /\ noetherian_module r (M i))
          ==> noetherian_module r (product_module k M)`,
    GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[FORALL_PAIR_FUN_THM; product_module; FST; SND; ETA_AX] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN DISCH_TAC THEN
      MATCH_MP_TAC FINITE_IMP_NOETHERIAN_MODULE THEN
      REWRITE_TAC[PRODUCT_GROUP; CARTESIAN_PRODUCT_EMPTY; FINITE_SING];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:K`; `k:K->bool`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`G:K->B group`; `e:K->A->B->B`]) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `(product_group k (G:K->B group),
       \a x. RESTRICTION k (\j. (e:K->A->B->B) j a (x j)))`;
      `(product_group (i INSERT k) (G:K->B group),
       \a x. RESTRICTION (i INSERT k) (\j. (e:K->A->B->B) j a (x j)))`;
      `((G:K->B group) i,(e:K->A->B->B) i)`; `\x. RESTRICTION (i INSERT k)
             (\j. if j = i then group_id((G:K->B group) i) else x j)`;
      `\x:K->B. x i`] NOETHERIAN_MODULE_SHORT_EXACT_SEQUENCE) THEN
    MP_TAC(ISPECL [`r:A ring`; `k:K->bool`;
                   `\j. (G:K->B group) j,(e:K->A->B->B) j`]
      MODULE_PRODUCT_MODULE) THEN
    MP_TAC(ISPECL [`r:A ring`; `i INSERT k:K->bool`;
                   `\j. (G:K->B group) j,(e:K->A->B->B) j`]
      MODULE_PRODUCT_MODULE) THEN
    MP_TAC(ISPECL [`r:A ring`; `i INSERT k:K->bool`;
                   `\j. (G:K->B group) j,(e:K->A->B->B) j`; `i:K`]
      MODULE_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
    ASM_SIMP_TAC[product_module; FORALL_IN_INSERT; ETA_AX; IN_INSERT] THEN
    REPEAT DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE; SHORT_EXACT_SEQUENCE] THEN
    SUBGOAL_THEN
     `group_homomorphism (product_group k G,product_group (i INSERT k) G)
       (\x. RESTRICTION (i INSERT k)
             (\j. if j = i then group_id((G:K->B group) i) else x j))`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_homomorphism; PRODUCT_GROUP; SUBSET;
                  FORALL_IN_IMAGE] THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_CARTESIAN_PRODUCT;
                  RESTRICTION_EXTENSION; FORALL_IN_INSERT] THEN
      SIMP_TAC[RESTRICTION; IN_INSERT; GROUP_ID] THEN
      SUBGOAL_THEN `!j:K. j IN k ==> ~(j = i)` (fun th -> SIMP_TAC[th]) THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN `!j:K. j IN k ==> ~(j = i)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[module_homomorphism; group_monomorphism] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION;
                  FORALL_IN_INSERT] THEN
      ASM_SIMP_TAC[RESTRICTION; IN_INSERT] THEN
      MODULE_ASM_SIMP_TAC[MODULE_SMUL_ID];
      REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_EXTENSION; FORALL_IN_INSERT] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
      EXISTS_TAC `k:K->bool` THEN
      EXISTS_TAC `\j. group_carrier((G:K->B group) j)` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:K`) THEN ASM_SIMP_TAC[];
      REWRITE_TAC[group_epimorphism] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]; ALL_TAC] THEN
      REWRITE_TAC[PRODUCT_GROUP; EXTENSION; IN_IMAGE] THEN
      X_GEN_TAC `y:B` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `z:K->B` STRIP_ASSUME_TAC) THEN
        RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
        ASM_SMT_TAC[IN_INSERT];
        DISCH_TAC THEN
        EXISTS_TAC
         `RESTRICTION (i INSERT k)
            (\j. if j = i then y else group_id((G:K->B group) j))` THEN
        REWRITE_TAC[RESTRICTION; IN_INSERT;
                    RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
        ASM_SMT_TAC[GROUP_ID]];
      REWRITE_TAC[group_image; group_kernel] THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `x:K->B` THEN DISCH_TAC THEN
        REWRITE_TAC[RESTRICTION; IN_INSERT] THEN
        FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
          [group_homomorphism]) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN(MP_TAC o SPEC `x:K->B`) THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; PRODUCT_GROUP] THEN
        X_GEN_TAC `z:K->B` THEN STRIP_TAC THEN
        EXISTS_TAC `RESTRICTION k (z:K->B)` THEN
        REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT]) THEN
        ASM_SIMP_TAC[IN_INSERT; RESTRICTION_UNIQUE_ALT] THEN
        REWRITE_TAC[RESTRICTION; FORALL_IN_INSERT] THEN
        X_GEN_TAC `j:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[]]]) in
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `product_module k (M:K->B group#(A->B->B))`;
      `(M:K->B group#(A->B->B)) i`; `\x:K->B. x i`]
     NOETHERIAN_MODULE_EPIMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[MODULE_PRODUCT_MODULE;
                 MODULE_EPIMORPHISM_PRODUCT_PROJECTION];
    MATCH_MP_TAC lemma THEN ASM_SIMP_TAC[]]);;

let NOETHERIAN_SUM_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        FINITE k /\
        (!i. i IN k ==> module r (M i) /\ noetherian_module r (M i))
        ==> noetherian_module r (sum_module k M)`,
  SIMP_TAC[SUM_MODULE_EQ_PRODUCT_MODULE; NOETHERIAN_PRODUCT_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* Finitely generated modules over a Noetherian ring. They are Noetherian,   *)
(* so that their submodules are finitely generated.                          *)
(* ------------------------------------------------------------------------- *)

let NOETHERIAN_MODULE_SPAN_SING = prove
 (`!r G (e:A->B->B) x.
        noetherian_ring r /\ module r (G,e) /\ x IN group_carrier G
        ==> noetherian_module r
             (subgroup_generated G (module_span r (G,e) {x}),e)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `(ring_additive_group r:A group,ring_mul r:A->A->A)`;
    `(subgroup_generated G (module_span r (G,(e:A->B->B)) {x}):B group,
     e:A->B->B)`; `\a. (e:A->B->B) a x`]
      NOETHERIAN_MODULE_EPIMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[REWRITE_RULE[ring_module] NOETHERIAN_RING_MODULE;
                  REWRITE_RULE[ring_module] MODULE_RING_MODULE] THEN
  SUBGOAL_THEN `module_span r (G,(e:A->B->B)) {x} subgroup_of G`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_MODULE_SPAN; SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  REWRITE_TAC[module_epimorphism; module_homomorphism] THEN
  ASM_SIMP_TAC[GROUP_EPIMORPHISM_INTO_SUBGROUP_EQ;
               GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ;
               GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT] THEN
  ASM_SIMP_TAC[MODULE_SPAN_SING; RING_ADDITIVE_GROUP; SIMPLE_IMAGE;
               SUBSET_REFL] THEN
  MODULE_ASM_SIMP_TAC[MODULE_MUL_SMUL]);;

let NOETHERIAN_MODULE_SPAN = prove
 (`!r G (e:A->B->B) b.
        noetherian_ring r /\ module r (G,e) /\ FINITE b
        ==> noetherian_module r
             (subgroup_generated G (module_span r (G,e) b),e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  ONCE_REWRITE_TAC[MODULE_SPAN_RESTRICT] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier G INTER b:B->bool) /\
    group_carrier G INTER b SUBSET group_carrier G`
  MP_TAC THENL [ASM_SIMP_TAC[FINITE_INTER; INTER_SUBSET]; ALL_TAC] THEN
  SPEC_TAC(`group_carrier G INTER b:B->bool`,`c:B->bool`) THEN
  REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SUBGOAL_THEN
   `!s. group_carrier(subgroup_generated G (module_span r (G,e) s)) =
        module_span r (G,(e:A->B->B)) s`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_MODULE_SPAN; SUBMODULE_IMP_SUBGROUP;
                  CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC FINITE_IMP_NOETHERIAN_MODULE THEN
    ASM_SIMP_TAC[MODULE_SUBMODULE; SUBMODULE_MODULE_SPAN] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{group_id G:B}` THEN
    REWRITE_TAC[FINITE_SING] THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_TRIVIAL] THEN SET_TAC[];
    MAP_EVERY X_GEN_TAC [`x:B`; `c:B->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[SET_RULE `(x:B) INSERT c = {x} UNION c`] THEN
    ASM_SIMP_TAC[MODULE_SPAN_UNION] THEN
    MATCH_MP_TAC NOETHERIAN_MODULE_SUBMODULE_SUM THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN; NOETHERIAN_MODULE_SPAN_SING]]);;

let NOETHERIAN_MODULE_EQ_FINITELY_GENERATED = prove
 (`!r (M:B group#(A->B->B)).
        noetherian_ring r /\ module r M
        ==> (noetherian_module r M <=>
             finitely_generated_module r M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  ASM_SIMP_TAC[NOETHERIAN_IMP_FINITELY_GENERATED_MODULE] THEN
  REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    NOETHERIAN_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER]);;

let FINITELY_GENERATED_MODULE_SUBMODULE = prove
 (`!r (M:B group#(A->B->B)) s.
        noetherian_ring r /\ module r M /\
        finitely_generated_module r M /\ submodule r M s
        ==> ?b. FINITE b /\ b SUBSET s /\ module_span r M b = s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MESON_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED; noetherian_module]);;

let FINITELY_GENERATED_MODULE_SUBMODULE_SPAN = prove
 (`!r (M:B group#(A->B->B)) b s.
        noetherian_ring r /\ module r M /\ FINITE b /\
        submodule r M s /\ s SUBSET module_span r M b
        ==> ?c. FINITE c /\ c SUBSET s /\ module_span r M c = s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    NOETHERIAN_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[noetherian_module] THEN
  DISCH_THEN(MP_TAC o SPEC `s:B->bool`) THEN
  ASM_SIMP_TAC[SUBMODULE_OF_SUBGROUP_GENERATED; SUBMODULE_MODULE_SPAN] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:B->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `module_span r (subgroup_generated G (module_span r (G,e) b),e) c =
    module_span r (G,(e:A->B->B)) c`
  (fun th -> ASM_MESON_TAC[th]) THEN
  MATCH_MP_TAC MODULE_SPAN_SUBGROUP_GENERATED THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Extension of homomorphisms. A homomorphism on a submodule n extends to    *)
(* n + rx, with x |-> w, if it sends c x to c w whenever c x is in n. Hence  *)
(* Baer's lemma for finitely generated modules over a principal ideal        *)
(* domain: a homomorphism into a divisible module (one in which every        *)
(* element is c z for every nonzero scalar c) from a submodule of a finitely *)
(* generated module extends to the whole module, and so does one along an    *)
(* injective homomorphism.                                                   *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_EXTEND_CYCLIC = prove
 (`!r G (e:A->B->B) H (f:A->C->C) n hn x w.
        module r (G,e) /\ module r (H,f) /\ submodule r (G,e) n /\
        module_homomorphism r ((subgroup_generated G n,e),(H,f)) hn /\
        x IN group_carrier G /\ w IN group_carrier H /\
        (!c. c IN ring_carrier r /\ e c x IN n ==> hn(e c x) = f c w)
        ==> ?pg. module_homomorphism r
                    ((subgroup_generated G
                       (group_setmul G n (module_span r (G,e) {x})),e),(H,f))
                    pg /\
                 (!z. z IN n ==> pg z = hn z) /\ pg x = w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `!z:B. z IN n ==> z IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC
   `module_homomorphism (r:A ring)
      ((subgroup_generated (G:B group) n,(e:A->B->B)),(H:C group,(f:A->C->C)))
      (hn:B->C)` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[SUBGROUP_GENERATED] o
    REWRITE_RULE[module_homomorphism; group_homomorphism; SUBSET;
                 FORALL_IN_IMAGE;
                 MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
                   (ASSUME `(n:B->bool) subgroup_of G`)]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`] MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SUB_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`] MODULE_SUB_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!z c z' c'.
      z IN n /\ c IN ring_carrier r /\ z' IN n /\ c' IN ring_carrier r /\
      group_mul G z ((e:A->B->B) c x) = group_mul G z' (e c' x)
      ==> group_mul H ((hn:B->C) z) ((f:A->C->C) c w) =
          group_mul H (hn z') (f c' w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(e:A->B->B) (ring_sub r c c') x IN n /\
                  e (ring_sub r c c') x = group_mul G (group_inv G z) z'`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`G:B group`; `(e:A->B->B) c x`; `(e:A->B->B) c' x`;
                     `z:B`; `z':B`]
        (GROUP_RULE
         `!G a b z z':A.
            a IN group_carrier G /\ b IN group_carrier G /\
            z IN group_carrier G /\ z' IN group_carrier G
            ==> (group_mul G z a = group_mul G z' b <=>
                 group_div G a b = group_mul G (group_inv G z) z')`)) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SMT_TAC[subgroup_of];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div H ((f:A->C->C) c w) (f c' w) =
      group_mul H (group_inv H ((hn:B->C) z)) (hn z')`
    MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `ring_sub r c c':A` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `w:C`)) (concl th) &&
        can (find_term ((=) `hn:B->C`)) (concl th))) THEN
      ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[subgroup_of];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`H:C group`; `(f:A->C->C) c w`; `(f:A->C->C) c' w`;
                   `(hn:B->C) z`; `(hn:B->C) z'`]
      (GROUP_RULE
       `!G a b z z':A.
          a IN group_carrier G /\ b IN group_carrier G /\
          z IN group_carrier G /\ z' IN group_carrier G
          ==> (group_mul G z a = group_mul G z' b <=>
               group_div G a b = group_mul G (group_inv G z) z')`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule (r:A ring) (G,(e:A->B->B))
      (group_setmul G n (module_span r (G,e) {x:B}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul G n (module_span (r:A ring) (G,(e:A->B->B)) {x:B}) =
    {group_mul G z (e c x) | z,c | z IN n /\ c IN ring_carrier r}`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[MODULE_SPAN_SING] THEN REWRITE_TAC[group_setmul] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G
      {group_mul G z ((e:A->B->B) c x) | z,c |
       z IN n /\ c IN ring_carrier r}) =
    {group_mul G z (e c x) | z,c | z IN n /\ c IN ring_carrier r}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      fst(strip_comb(concl th)) =
      `submodule:A ring->B group#(A->B->B)->(B->bool)->bool`)) THEN
    SIMP_TAC[submodule];
    ALL_TAC] THEN
  ABBREV_TAC
   `pg = \y:B. @v:C. ?z c. z IN n /\ c IN ring_carrier r /\
                           y = group_mul G z ((e:A->B->B) c x) /\
                           v = group_mul H ((hn:B->C) z)
                                           ((f:A->C->C) c w)` THEN
  SUBGOAL_THEN
   `!z c. z IN n /\ c IN ring_carrier r
          ==> (pg:B->C) (group_mul G z ((e:A->B->B) c x)) =
              group_mul H ((hn:B->C) z) ((f:A->C->C) c w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "pg" THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `v:C` THEN BETA_TAC THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `z':B`
        (X_CHOOSE_THEN `c':A` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN
      MAP_EVERY EXISTS_TAC [`z:B`; `c:A`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `pg:B->C` THEN
  MP_TAC(MATCH_MP MODULE_IMP_ABELIAN_GROUP
    (ASSUME `module (r:A ring) (G:B group,(e:A->B->B))`)) THEN
  MP_TAC(MATCH_MP MODULE_IMP_ABELIAN_GROUP
    (ASSUME `module (r:A ring) (H:C group,(f:A->C->C))`)) THEN
  REWRITE_TAC[ABELIAN_GROUP_MUL_AC] THEN STRIP_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `module (r:A ring) (G:B group,(e:A->B->B))`)) THEN
     MP_TAC(MATCH_MP th (ASSUME `module (r:A ring) (H:C group,(f:A->C->C))`)))
    [MODULE_ADD_SMUL; MODULE_SMUL_MUL; MODULE_MUL_SMUL; MODULE_0_SMUL;
     MODULE_1_SMUL] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `!a z:B. a IN ring_carrier r /\ z IN n ==> (e:A->B->B) a z IN n`
  ASSUME_TAC THENL [ASM_SMT_TAC[submodule]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBGROUP_GENERATED] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                FORALL_IN_GSPEC] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
      X_GEN_TAC `z1:B` THEN DISCH_TAC THEN X_GEN_TAC `c1:A` THEN DISCH_TAC THEN
      X_GEN_TAC `z2:B` THEN DISCH_TAC THEN X_GEN_TAC `c2:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `group_mul G (group_mul G z1 ((e:A->B->B) c1 x))
                    (group_mul G z2 (e c2 x)) =
        group_mul G (group_mul G z1 z2) (e (ring_add r c1 c2) x)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL];
        ASM_SIMP_TAC[RING_ADD; IN_SUBGROUP_MUL; GROUP_MUL]];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(e:A->B->B) a (group_mul G z (e c x)) =
        group_mul G (e a z) (e (ring_mul r a c) x)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL];
        ASM_SIMP_TAC[RING_MUL; GROUP_MUL]]];
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_mul G z ((e:A->B->B) (ring_0 r) x) = z`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_RID]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    ASM_SIMP_TAC[RING_0; GROUP_MUL_LID; GROUP_MUL_RID];
    SUBGOAL_THEN `group_mul G (group_id G) ((e:A->B->B) (ring_1 r) x) = x`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_LID]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    ASM_SIMP_TAC[RING_1; IN_SUBGROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID]]);;

let MODULE_HOMOMORPHISM_EXTEND_DIVISIBLE = prove
 (`!r G (e:A->B->B) (H:C group) (f:A->C->C) n hn.
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e) /\
        module r (H,f) /\
        (!c y. c IN ring_carrier r /\ ~(c = ring_0 r) /\ y IN group_carrier H
               ==> ?z. z IN group_carrier H /\ f c z = y) /\
        submodule r (G,e) n /\
        module_homomorphism r ((subgroup_generated G n,e),(H,f)) hn
        ==> ?hg. module_homomorphism r ((G,e),(H,f)) hg /\
                 !z. z IN n ==> hg z = hn z`,
  REPEAT GEN_TAC THEN INTRO_TAC "PID MG FG MH DIV SN HN" THEN
  SUBGOAL_THEN `noetherian_module r (G:B group,(e:A->B->B))`
  MP_TAC THENL
   [ASM_MESON_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED;
                  PID_IMP_NOETHERIAN_RING];
    ASM_SIMP_TAC[NOETHERIAN_MODULE_EQ_MAXIMAL]] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{s | submodule r (G,(e:A->B->B)) s /\ n SUBSET s /\
         ?hs. module_homomorphism r
                ((subgroup_generated G s,e),(H:C group,(f:A->C->C))) hs /\
              !z. z IN n ==> hs z = (hn:B->C) z}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [SIMP_TAC[] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `n:B->bool` THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
    EXISTS_TAC `hn:B->C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:B->bool`
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `hk:B->C` STRIP_ASSUME_TAC))) THEN
  ASM_CASES_TAC `k = group_carrier(G:B group)` THENL
   [EXISTS_TAC `hk:B->C` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `module_homomorphism r
        ((subgroup_generated G (k:B->bool),(e:A->B->B)),
         (H:C group,(f:A->C->C))) (hk:B->C)` THEN
    ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x:B. x IN group_carrier G /\ ~(x IN k)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_IMP_SUBSET; SUBSET_ANTISYM; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(k:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN k ==> (hk:B->C) z IN group_carrier H) /\
    (!a z. a IN ring_carrier r /\ z IN k
           ==> hk((e:A->B->B) a z) = (f:A->C->C) a (hk z))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism r
        ((subgroup_generated G (k:B->bool),(e:A->B->B)),
         (H:C group,(f:A->C->C))) (hk:B->C)` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal r {c | c IN ring_carrier r /\ (e:A->B->B) c x IN k}`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBMODULE_RING_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                   `ring_mul r:A->A->A`; `G:B group`;
                   `e:A->B->B`; `\a:A. (e:A->B->B) a x`; `k:B->bool`]
      SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; RING_ADDITIVE_GROUP] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[module_homomorphism; ring_module] THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT;
                   RING_ADDITIVE_GROUP] THEN
      ASM_SMT_TAC[MODULE_MUL_SMUL];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?w. w IN group_carrier H /\
        !c. c IN ring_carrier r /\ (e:A->B->B) c x IN k
            ==> (hk:B->C)(e c x) = (f:A->C->C) c w`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `?d. d IN ring_carrier r /\
          ideal_generated r {d} =
          {c | c IN ring_carrier r /\ (e:A->B->B) c x IN k}`
    MP_TAC THENL
     [UNDISCH_TAC
       `ring_ideal r {c | c IN ring_carrier r /\ (e:A->B->B) c x IN k}` THEN
      USE_THEN "PID" MP_TAC THEN REWRITE_TAC[PID; principal_ideal] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING] THEN
    GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(LABEL_TAC "DD") THEN
    ASM_CASES_TAC `d:A = ring_0 r` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      EXISTS_TAC `group_id H:C` THEN REWRITE_TAC[GROUP_ID] THEN
      X_GEN_TAC `c:A` THEN
      USE_THEN "DD" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[RING_DIVIDES_ZERO] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
        MODULE_0_SMUL) THEN
      MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`]
        MODULE_SMUL_ID) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> SIMP_TAC[th; RING_0]) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      UNDISCH_TAC
       `module_homomorphism r
          ((subgroup_generated G (k:B->bool),(e:A->B->B)),
           (H:C group,(f:A->C->C))) (hk:B->C)` THEN
      SIMP_TAC[module_homomorphism; group_homomorphism;
               CONJUNCT2 SUBGROUP_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->B->B) d x IN k` ASSUME_TAC THENL
     [USE_THEN "DD" (MP_TAC o SPEC `d:A`) THEN
      REWRITE_TAC[RING_DIVIDES_REFL] THEN
      UNDISCH_TAC `(d:A) IN ring_carrier r` THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    USE_THEN "DIV" (fun th -> X_CHOOSE_THEN `w:C` STRIP_ASSUME_TAC
      (MP (SPECL [`d:A`; `(hk:B->C)((e:A->B->B) d x)`] th)
          (CONJ (ASSUME `(d:A) IN ring_carrier r`)
           (CONJ (ASSUME `~(d:A = ring_0 r)`)
                (MP (SPEC `(e:A->B->B) d x`
                      (ASSUME `!z. z IN k ==> (hk:B->C) z IN group_carrier H`))
                    (ASSUME `(e:A->B->B) d x IN k`)))))) THEN
    EXISTS_TAC `w:C` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `c:A` THEN
    USE_THEN "DD" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (X_CHOOSE_THEN `q:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    SUBGOAL_THEN `ring_mul r d q:A = ring_mul r q d` SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
      MODULE_MUL_SMUL) THEN
    MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`]
      MODULE_MUL_SMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                 `f:A->C->C`; `k:B->bool`; `hk:B->C`; `x:B`; `w:C`]
    MODULE_HOMOMORPHISM_EXTEND_CYCLIC) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `pg:B->C` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `group_setmul G k (module_span r (G,(e:A->B->B)) {x:B})` o
    check (fun th -> is_forall(concl th) &&
                     can (find_term
                       ((=) `(PSUBSET):(B->bool)->(B->bool)->bool`))
                         (concl th))) THEN
  MATCH_MP_TAC(TAUT `p /\ q ==> (p ==> ~q) ==> r`) THEN
  SUBGOAL_THEN
   `(k:B->bool) SUBSET
    group_setmul G k (module_span r (G,(e:A->B->B)) {x:B}) /\
    x IN group_setmul G k (module_span r (G,e) {x})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`z:B`; `group_id G:B`] THEN
      ASM_SIMP_TAC[MODULE_SPAN_0] THEN
      ASM_SMT_TAC[GROUP_MUL_RID; SUBGROUP_OF_IMP_SUBSET; SUBSET];
      MAP_EVERY EXISTS_TAC [`group_id G:B`; `x:B`] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; IN_SUBGROUP_ID] THEN
      MATCH_MP_TAC MODULE_SPAN_INC THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_SING]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
    ASM SET_TAC[];
    EXISTS_TAC `pg:B->C` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET];
    ASM SET_TAC[]]);;

let MODULE_HOMOMORPHISM_EXTEND_DIVISIBLE_INJECTIVE = prove
 (`!r G (e:A->B->B) (H:C group) (eh:A->C->C) (R:D group) (er:A->D->D) f ph.
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e) /\
        module r (H,eh) /\
        (!c y. c IN ring_carrier r /\ ~(c = ring_0 r) /\ y IN group_carrier H
               ==> ?z. z IN group_carrier H /\ eh c z = y) /\
        module r (R,er) /\
        module_homomorphism r ((R,er),(G,e)) f /\
        (!x y. x IN group_carrier R /\ y IN group_carrier R /\ f x = f y
               ==> x = y) /\
        module_homomorphism r ((R,er),(H,eh)) ph
        ==> ?hg. module_homomorphism r ((G,e),(H,eh)) hg /\
                 !x. x IN group_carrier R ==> hg(f x) = ph x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `submodule r (G:B group,e:A->B->B) (IMAGE (f:D->B) (group_carrier R))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(R:D group,er:A->D->D)`;
                   `(G:B group,e:A->B->B)`; `f:D->B`;
                   `group_carrier(R:D group)`]
      SUBMODULE_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[SUBMODULE_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_isomorphism r
     ((R:D group,er:A->D->D),
      (subgroup_generated G (IMAGE (f:D->B) (group_carrier R)),
       (e:A->B->B))) f`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(R:D group,er:A->D->D)`;
                   `(G:B group,e:A->B->B)`; `f:D->B`]
      MODULE_ISOMORPHISM_ONTO_IMAGE) THEN
    REWRITE_TAC[module_on; FST; SND; group_image] THEN
    MATCH_MP_TAC(TAUT `p /\ q ==> (p ==> (r <=> q)) ==> r`) THEN
    ASM_REWRITE_TAC[module_monomorphism; group_monomorphism] THEN
    ASM_MESON_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `R:D group`; `er:A->D->D`;
                 `subgroup_generated G (IMAGE (f:D->B) (group_carrier R))`;
                 `e:A->B->B`; `f:D->B`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->D` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                 `eh:A->C->C`; `IMAGE (f:D->B) (group_carrier R)`;
                 `(ph:D->C) o (g:B->D)`]
    MODULE_HOMOMORPHISM_EXTEND_DIVISIBLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(R:D group,er:A->D->D)` THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `hg:B->C` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:D` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE; o_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The product jN of an ideal j and a submodule N: the span of the a x for a *)
(* in j and x in N (module_ideal_product r M j s is defined for any sets j   *)
(* and s). It is a submodule inside N, monotone in j and in N, and its image *)
(* under a homomorphism is the product of j and the image. Its elements are  *)
(* combinations of generators of N with coefficients in j, and of generators *)
(* of j with coefficients in N.                                              *)
(* ------------------------------------------------------------------------- *)

let module_ideal_product = new_definition
 `module_ideal_product r (M:B group#(A->B->B)) j s =
        module_span r M {SND M a x | a,x | a IN j /\ x IN s}`;;

let MODULE_IDEAL_PRODUCT_PAIR = prove
 (`!r G (e:A->B->B) j s.
        module_ideal_product r (G,e) j s =
        module_span r (G,e) {e a x | a,x | a IN j /\ x IN s}`,
  REWRITE_TAC[module_ideal_product]);;

let SUBMODULE_MODULE_IDEAL_PRODUCT = prove
 (`!r (M:B group#(A->B->B)) j s.
        module r M
        ==> submodule r M (module_ideal_product r M j s)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  SIMP_TAC[module_ideal_product; SUBMODULE_MODULE_SPAN]);;

let MODULE_IDEAL_PRODUCT_MINIMAL = prove
 (`!r G (e:A->B->B) j s t.
        submodule r (G,e) t /\ (!a x. a IN j /\ x IN s ==> e a x IN t)
        ==> module_ideal_product r (G,e) j s SUBSET t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_ideal_product] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM SET_TAC[]);;

let MODULE_IDEAL_PRODUCT_INC = prove
 (`!r G (e:A->B->B) j s a x.
        module r (G,e) /\ ring_ideal r j /\
        a IN j /\ x IN s /\ x IN group_carrier G
        ==> e a x IN module_ideal_product r (G,e) j s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_ideal_product] THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER] MODULE_SPAN_SUPERSET_GEN) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let MODULE_IDEAL_PRODUCT_SUBSET = prove
 (`!r (M:B group#(A->B->B)) j s.
        ring_ideal r j /\ submodule r M s
        ==> module_ideal_product r M j s SUBSET s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN
  ASM_SMT_TAC[submodule; RING_IDEAL_IMP_SUBSET; SUBSET]);;

let MODULE_IDEAL_PRODUCT_SUBSET_CARRIER = prove
 (`!r (M:B group#(A->B->B)) j s.
        module_ideal_product r M j s SUBSET group_carrier(FST M)`,
  REWRITE_TAC[module_ideal_product; MODULE_SPAN_SUBSET_GEN]);;

let MODULE_IDEAL_PRODUCT_MONO = prove
 (`!r (M:B group#(A->B->B)) j k s t.
        j SUBSET k /\ s SUBSET t
        ==> module_ideal_product r M j s SUBSET module_ideal_product r M k t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_ideal_product] THEN
  MATCH_MP_TAC MODULE_SPAN_MONO THEN ASM SET_TAC[]);;

let MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f j t.
        module r M /\ module_homomorphism r (M,N) f /\
        j SUBSET ring_carrier r /\ t SUBSET group_carrier(FST M)
        ==> IMAGE f (module_ideal_product r M j t) =
            module_ideal_product r N j (IMAGE f t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_ideal_product] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    ASM_MESON_TAC[MODULE_SMUL_GEN; SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [module_homomorphism]) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  ASM_MESON_TAC[SUBSET]);;

let MODULE_IDEAL_PRODUCT_CARRIER = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M /\ submodule r M s
        ==> module_ideal_product r M (ring_carrier r) s = s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`] THEN
  STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_SIMP_TAC[MODULE_IDEAL_PRODUCT_SUBSET; RING_IDEAL_CARRIER] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `x = (e:A->B->B) (ring_1 r) x` SUBST1_TAC THENL
   [ASM_MESON_TAC[MODULE_1_SMUL];
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
    ASM_REWRITE_TAC[RING_IDEAL_CARRIER; RING_1]]);;

let MODULE_IDEAL_PRODUCT_ZERO = prove
 (`!r G (e:A->B->B) s.
        module r (G,e) /\ s SUBSET group_carrier G
        ==> module_ideal_product r (G,e) {ring_0 r} s = {group_id G}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_TRIVIAL; IN_SING] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; MODULE_ASM_SIMP_TAC[]];
    REWRITE_TAC[SING_SUBSET] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `{ring_0 r:A}`;
                   `s:B->bool`] SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[submodule; subgroup_of]]);;

(* The elements of the product of an ideal j and the span of a finite set b  *)
(* are linear combinations of b with coefficients in j.                      *)
let MODULE_IDEAL_PRODUCT_SPAN_REPRESENTATION = prove
 (`!r G (e:A->B->B) j b x.
        module r (G,e) /\ ring_ideal r j /\ FINITE b /\
        b SUBSET group_carrier G /\
        x IN module_ideal_product r (G,e) j (module_span r (G,e) b)
        ==> ?c. (!z. c z IN j) /\ x = group_sum G b (\z. e (c z) z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  ABBREV_TAC `ph = \c. group_sum G b (\z:B. (e:A->B->B) (c z) z)` THEN
  ABBREV_TAC
   `J = {c | c IN group_carrier(FST(free_module (r:A ring) (b:B->bool))) /\
             !z. z IN b ==> c z IN (j:A->bool)}` THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (free_module r (b:B->bool),(G:B group,e:A->B->B)) (ph:(B->A)->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `G:B group`; `e:A->B->B`;
                   `\z:B. z`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
    ASM_REWRITE_TAC[GSYM SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (G:B group,e:A->B->B)
              (IMAGE (ph:(B->A)->B) (J:(B->A)->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `free_module (r:A ring) (b:B->bool)` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "J" THEN
    MATCH_MP_TAC SUBMODULE_FREE_MODULE_COORDINATES THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product r (G,e:A->B->B) j (module_span r (G,e) b) SUBSET
    IMAGE (ph:(B->A)->B) J`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN
    ASM_SIMP_TAC[MODULE_SPAN_FREE_MODULE_IMAGE] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `d:B->A` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `SND(free_module (r:A ring) (b:B->bool)) a d` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`a:A`; `d:B->A`] o CONJUNCT2 o
        GEN_REWRITE_RULE I [module_homomorphism]) THEN
      ASM_SIMP_TAC[SND];
      EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(MATCH_MP MODULE_SMUL_GEN
         (ISPECL [`r:A ring`; `b:B->bool`] MODULE_FREE_MODULE)) THEN
        ASM_SIMP_TAC[];
        SIMP_TAC[FREE_MODULE; RESTRICTION] THEN
        X_GEN_TAC `z:B` THEN DISCH_TAC THEN
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
        EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[]]];
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "J" THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\z. if z IN b then (c:B->A) z else ring_0 r` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[IN_RING_IDEAL_0];
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "ph" THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[]]]);;

(* The elements of the product of a submodule s and the ideal generated by   *)
(* the a i, for i in a finite set k, are sums of a i times u i with the u i  *)
(* in s.                                                                     *)
let MODULE_IDEAL_PRODUCT_GENERATED_REPRESENTATION = prove
 (`!r (M:B group#(A->B->B)) k (a:K->A) s x.
        module r M /\ submodule r M s /\ FINITE k /\
        (!i. i IN k ==> a i IN ring_carrier r) /\
        x IN module_ideal_product r M (ideal_generated r (IMAGE a k)) s
        ==> ?u. (!i. i IN k ==> u i IN s) /\
                x = group_sum (FST M) k (\i. SND M (a i) (u i))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `k:K->bool`;
                       `a:K->A`; `s:B->bool`; `x:B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[submodule; subgroup_of] o
    check (fun th -> concl th = `submodule (r:A ring) (G,(e:A->B->B))
      (s:B->bool)`)) THEN
  SUBGOAL_THEN `!y:B. y IN s ==> y IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `N = sum_module (k:K->bool) (\i. module_on (G:B group,e:A->B->B) s)` THEN
  ABBREV_TAC `ph = \u:K->B. group_sum G k (\i. (e:A->B->B) (a i) (u i))` THEN
  SUBGOAL_THEN
   `module r (N:(K->B)group#(A->(K->B)->(K->B))) /\
    module_homomorphism r (N,(G:B group,e:A->B->B)) (ph:(K->B)->B) /\
    group_carrier(FST N) = cartesian_product k (\i. s)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "N" THEN REWRITE_TAC[MODULE_SUM_MODULE] THEN
      ASM_SIMP_TAC[MODULE_MODULE_ON];
      MP_TAC(ISPECL
       [`r:A ring`; `k:K->bool`; `\i:K. module_on (G:B group,e:A->B->B) s`;
        `G:B group`; `e:A->B->B`; `\i:K. (e:A->B->B) (a i)`]
       MODULE_HOMOMORPHISM_GROUP_SUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_SIMP_TAC[];
      EXPAND_TAC "N" THEN REWRITE_TAC[SUM_MODULE] THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP CARRIER_MODULE_ON_SUBMODULE th]) THEN
      ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM]];
    ALL_TAC] THEN
  ABBREV_TAC
   `t = IMAGE (ph:(K->B)->B) (cartesian_product k (\i:K. s:B->bool))` THEN
  SUBGOAL_THEN `submodule r (G:B group,e:A->B->B) t` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `N:(K->B)group#(A->(K->B)->(K->B))`;
      `(G:B group,e:A->B->B)`; `ph:(K->B)->B`] SUBMODULE_GROUP_IMAGE_GEN) THEN
    ASM_REWRITE_TAC[group_image; FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:K->B. (!i. i IN k ==> u i IN s)
             ==> group_sum G k (\i. (e:A->B->B) (a i) (u i)) IN t`
  (LABEL_TAC "sums") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "t" THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `RESTRICTION k (u:K->B)` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    EXPAND_TAC "ph" THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[submodule; subgroup_of] o
    check (fun th -> concl th = `submodule (r:A ring) (G,(e:A->B->B))
      (t:B->bool)`)) THEN
  SUBGOAL_THEN
   `ideal_generated r (IMAGE (a:K->A) k) SUBSET
    {c | c IN ring_carrier r /\ !w. w IN s ==> (e:A->B->B) c w IN t}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `w:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(e:A->B->B) (a i) w =
        group_sum G k (\l:K. e (a l) (if l = i then w else group_id G))`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `group_sum G {i:K} (\l:K. (e:A->B->B) (a l)
            (if l = i then w else group_id G))` THEN
        CONJ_TAC THENL
         [REWRITE_TAC[GROUP_SUM_SING] THEN MODULE_ASM_SIMP_TAC[];
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
          ASM_REWRITE_TAC[SING_SUBSET; IN_SING] THEN
          REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[]];
        USE_THEN "sums" MATCH_MP_TAC THEN
        X_GEN_TAC `l:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
      MODULE_ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product (r:A ring) (G,(e:A->B->B))
      (ideal_generated r (IMAGE (a:K->A) k)) (s:B->bool) SUBSET (t:B->bool)`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`c:A`; `w:B`] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `ideal_generated r (IMAGE (a:K->A) k) SUBSET
      {c | c IN ring_carrier r /\ !w. w IN s ==> (e:A->B->B) c w IN t}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o SPEC `c:A`) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o SPEC `x:B` o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[IN_IMAGE; IN_CARTESIAN_PRODUCT] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:K->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u:K->B` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "ph" THEN REWRITE_TAC[]]);;

let MODULE_IDEAL_PRODUCT_INSERT = prove
 (`!r G (e:A->B->B) j a.
        module r (G,e) /\ ring_ideal r j /\ a IN ring_carrier r
        ==> module_ideal_product r (G,e) (ideal_generated r (a INSERT j))
                                 (group_carrier G) =
            group_setmul G (module_ideal_product r (G,e) j (group_carrier G))
                           (IMAGE (e a) (group_carrier G))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = group_setmul G
                   (module_ideal_product r (G,e) j (group_carrier G))
                   (IMAGE ((e:A->B->B) a) (group_carrier G))` THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC SUBMODULE_SETMUL_IMAGE_SMUL THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)
      subgroup_of G /\
    IMAGE (e a) (group_carrier G) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_MODULE_IDEAL_PRODUCT;
                  SUBMODULE_IMAGE_SMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product r (G,(e:A->B->B)) j (group_carrier G) SUBSET t /\
    IMAGE (e a) (group_carrier G) SUBSET t`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[GROUP_SETMUL_INC]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) INSERT j SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET] THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ideal_generated r ((a:A) INSERT j) SUBSET
      {c | c IN ring_carrier r /\
           !x. x IN group_carrier G ==> (e:A->B->B) c x IN t}`
    MP_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[RING_IDEAL_MODULE_COLON] THEN
      REWRITE_TAC[INSERT_SUBSET; SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        UNDISCH_TAC `IMAGE ((e:A->B->B) a) (group_carrier G) SUBSET t` THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
        X_GEN_TAC `d:A` THEN DISCH_TAC THEN CONJ_TAC THENL
         [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        UNDISCH_TAC
         `module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)
          SUBSET t` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`;
                   `ideal_generated r ((a:A) INSERT j)`;
                   `group_carrier G:B->bool`]
           SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
    EXPAND_TAC "t" THEN
    REWRITE_TAC[group_setmul; SUBSET; FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `(x:B) IN module_ideal_product (r:A ring) (G,(e:A->B->B))
                              j (group_carrier G)`
      THEN SPEC_TAC(`x:B`,`x:B`) THEN REWRITE_TAC[GSYM SUBSET] THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM SET_TAC[];
      UNDISCH_TAC `(y:B) IN IMAGE ((e:A->B->B) a) (group_carrier G)` THEN
      REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM SET_TAC[]]]);;

(* In r as a module over itself: the sum of an ideal j and the multiples of  *)
(* a is the ideal generated by a and j.                                      *)
let RING_MODULE_SETMUL_IDEAL = prove
 (`!r j a:A.
        ring_ideal r j /\ a IN ring_carrier r
        ==> group_setmul (FST(ring_module r)) j
             (IMAGE (SND(ring_module r) a)
                    (group_carrier(FST(ring_module r)))) =
            ideal_generated r (a INSERT j)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EXTENSION; IN_IDEAL_GENERATED_INSERT_IDEAL] THEN
  REWRITE_TAC[ring_module; FST; SND; group_setmul; RING_ADDITIVE_GROUP;
              IN_ELIM_THM; IN_IMAGE] THEN
  ASM_MESON_TAC[RING_ADD_SYM; RING_MUL; RING_IDEAL_IMP_SUBSET; SUBSET]);;

(* Modulo jM the multiples of x by the elements of the coset of a modulo j   *)
(* are those of the coset of a x: jM + (a + j) x = jM + a x.                 *)
let MODULE_IDEAL_PRODUCT_RIGHT_COSET_SMUL = prove
 (`!r G (e:A->B->B) j a x.
        module r (G,e) /\ ring_ideal r j /\
        a IN ring_carrier r /\ x IN group_carrier G
        ==> group_setmul G (module_ideal_product r (G,e) j (group_carrier G))
              (IMAGE (\b. e b x) (right_coset (ring_additive_group r) j a)) =
            right_coset G (module_ideal_product r (G,e) j (group_carrier G))
                        (e a x)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `n = module_ideal_product r (G:B group,e:A->B->B) j (group_carrier G)` THEN
  SUBGOAL_THEN `submodule r (G:B group,e:A->B->B) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!b. b IN j ==> (e:A->B->B) (ring_add r b a) x =
                   group_mul G (e b x) (e a x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_ADD_SMUL th)) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\b. (e:A->B->B) b x) (right_coset (ring_additive_group r) j a) =
    right_coset G (IMAGE (\b. e b x) j) (e a x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[right_coset; group_setmul; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_SING] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[right_coset] THEN
  SUBGOAL_THEN
   `IMAGE (\b. (e:A->B->B) b x) j SUBSET n /\
    ~(IMAGE (\b. (e:A->B->B) b x) j = {})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN EXPAND_TAC "n" THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IMAGE_EQ_EMPTY] THEN
      ASM_MESON_TAC[RING_IDEAL_IMP_SUBGROUP; SUBGROUP_OF_IMP_NONEMPTY]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SETMUL_ASSOC o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SING_SUBSET] THEN CONJ_TAC THENL
     [ASM SET_TAC[];
      FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `IMAGE (\b. (e:A->B->B) b x) j`]
                GROUP_SETMUL_RSUBSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[]);;

(* For an algebra s over r, the product js is an ideal of s: the ideal that  *)
(* the image of j generates (MODULE_IDEAL_PRODUCT_ALGEBRA_MODULE).           *)
let RING_IDEAL_MODULE_IDEAL_PRODUCT_ALGEBRA = prove
 (`!r r' (f:A->B) j.
        ring_homomorphism(r,r') f /\ ring_ideal r j
        ==> ring_ideal r'
             (module_ideal_product r (algebra_module (r,r') f) j
                                   (ring_carrier r'))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  REWRITE_TAC[algebra_module] THEN DISCH_TAC THEN
  ABBREV_TAC
   `t = module_ideal_product r
         (ring_additive_group r',(\a y. ring_mul r' ((f:A->B) a) y)) j
         (ring_carrier r')` THEN
  SUBGOAL_THEN
   `submodule r (ring_additive_group r',(\a y. ring_mul r' ((f:A->B) a) y)) t`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r':B group`;
                 `\a y. ring_mul r' ((f:A->B) a) y`; `t:B->bool`]
    SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r ==> (f:A->B) a IN ring_carrier r'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_ideal; SUBSET] THEN
  MAP_EVERY X_GEN_TAC [`z:B`; `y:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `t SUBSET {y | y IN ring_carrier r' /\ ring_mul r' z y IN (t:B->bool)}`
  MP_TAC THENL
   [ALL_TAC; ASM SET_TAC[]] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[submodule; subgroup_of; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_RZERO; RING_NEG; RING_ADD; RING_MUL;
                 RING_MUL_RNEG; RING_ADD_LDISTRIB] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul r' z (ring_mul r' ((f:A->B) a) x) =
      ring_mul r' (f a) (ring_mul r' z x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_AC]; ASM_SIMP_TAC[RING_MUL]];
    MAP_EVERY X_GEN_TAC [`a:A`; `w:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_MUL] THEN
    SUBGOAL_THEN
     `ring_mul r' z (ring_mul r' ((f:A->B) a) w) =
      ring_mul r' (f a) (ring_mul r' z w)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_MUL_AC]; ALL_TAC] THEN
    EXPAND_TAC "t" THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r':B group`;
                   `\a y. ring_mul r' ((f:A->B) a) y`; `j:A->bool`;
                   `ring_carrier r':B->bool`; `a:A`; `ring_mul r' z w:B`]
      MODULE_IDEAL_PRODUCT_INC) THEN
    ASM_SIMP_TAC[RING_ADDITIVE_GROUP; RING_MUL]]);;

let MODULE_IDEAL_PRODUCT_ALGEBRA_SUBSET = prove
 (`!r s (h:A->B) j n.
        ring_homomorphism(r,s) h /\ ring_ideal s n /\
        (!a. a IN j ==> h a IN n)
        ==> module_ideal_product r (algebra_module (r,s) h) j (ring_carrier s)
            SUBSET n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[algebra_module] THEN
  MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `n:B->bool`] SUBMODULE_RING_MODULE) THEN
    ASM_REWRITE_TAC[ring_module; submodule] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[]]);;

let MODULE_IDEAL_PRODUCT_ALGEBRA_INC = prove
 (`!r s (h:A->B) j a.
        ring_homomorphism(r,s) h /\ ring_ideal r j /\ a IN j
        ==> h a IN module_ideal_product r (algebra_module (r,s) h) j
                                         (ring_carrier s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group s:B group`;
                 `\a x. ring_mul s ((h:A->B) a) x`; `j:A->bool`;
                 `ring_carrier s:B->bool`; `a:A`; `ring_1 s:B`]
    MODULE_IDEAL_PRODUCT_INC) THEN
  ASM_SIMP_TAC[REWRITE_RULE[algebra_module] MODULE_ALGEBRA_MODULE; RING_1;
               RING_ADDITIVE_GROUP; RING_MUL_RID; algebra_module]);;

let MODULE_IDEAL_PRODUCT_ALGEBRA_MODULE = prove
 (`!r s (h:A->B) j.
        ring_homomorphism(r,s) h /\ ring_ideal r j
        ==> module_ideal_product r (algebra_module (r,s) h) j
                                 (ring_carrier s) =
            ideal_generated s (IMAGE h j)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_ALGEBRA_SUBSET THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_IDEAL_IMP_SUBSET; SUBSET];
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_MODULE_IDEAL_PRODUCT_ALGEBRA] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[MODULE_IDEAL_PRODUCT_ALGEBRA_INC]]);;

(* ------------------------------------------------------------------------- *)
(* The determinant trick and Nakayama's lemma. If M is finitely generated    *)
(* and jM = M, then some a congruent to 1 modulo j kills M. It is proved     *)
(* here relative to a submodule n, with M = n + jM and aM inside n, by       *)
(* induction on a generating set rather than with determinants. Nakayama's   *)
(* lemma follows for the ideals j with 1 + j consisting of units, which are  *)
(* the ideals inside the Jacobson radical, and so for the maximal ideal of a *)
(* local ring: if M = n + jM then n = M, and if M = jM then M is trivial.    *)
(* ------------------------------------------------------------------------- *)

let MODULE_DETERMINANT_TRICK_RELATIVE = prove
 (`!r G (e:A->B->B) j b n.
        module r (G,e) /\ ring_ideal r j /\ FINITE b /\
        submodule r (G,e) n /\ b SUBSET group_carrier G /\
        module_span r (G,e) b SUBSET
        group_setmul G n
          (module_ideal_product r (G,e) j (module_span r (G,e) b))
        ==> ?a. a IN ring_carrier r /\ ring_sub r a (ring_1 r) IN j /\
                !x. x IN module_span r (G,e) b ==> e a x IN n`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [X_GEN_TAC `n:B->bool` THEN REPEAT DISCH_TAC THEN
    EXISTS_TAC `ring_1 r:A` THEN
    SIMP_TAC[RING_1; RING_SUB_REFL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `module_span r (G,(e:A->B->B)) {} SUBSET {group_id G}`
    MP_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
      ASM_SIMP_TAC[SUBMODULE_TRIVIAL; INTER_EMPTY; EMPTY_SUBSET];
      REWRITE_TAC[SUBSET; IN_SING] THEN
      DISCH_THEN(fun th -> X_GEN_TAC `y:B` THEN
        DISCH_THEN(SUBST1_TAC o MATCH_MP th)) THEN
      MODULE_ASM_SIMP_TAC[RING_1; GROUP_ID] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
      SIMP_TAC[subgroup_of]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `b:B->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
  X_GEN_TAC `n:B->bool` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN module_span r (G,(e:A->B->B)) (x INSERT b) <=>
        ?c z. c IN ring_carrier r /\ z IN module_span r (G,e) b /\
              y = group_mul G (e c x) z`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_SPAN_INSERT; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (G,(e:A->B->B)) {e c x | c IN ring_carrier r} /\
    submodule r (G,e) {e c x | c IN j} /\
    submodule r (G,e) (module_span r (G,e) b) /\
    submodule r (G,e) (module_ideal_product r (G,e) j (module_span r (G,e) b))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_IDEAL_SMUL; SUBMODULE_MODULE_SPAN;
                 SUBMODULE_MODULE_IDEAL_PRODUCT] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`]
      MODULE_SPAN_SING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. submodule r (G,e) s /\ submodule r (G,(e:A->B->B)) t
          ==> submodule r (G,e) (group_setmul G s t) /\
              s SUBSET group_carrier G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_GROUP_SETMUL; SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G,e) b SUBSET module_span r (G,(e:A->B->B)) (x INSERT b) /\
    x IN module_span r (G,e) (x INSERT b)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER] MODULE_SPAN_SUPERSET_GEN) THEN
    ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN module_span r (G,e) (x INSERT b)
        ==> ?u w. u IN n /\
                  w IN module_ideal_product r (G,e) j
                         (module_span r (G,(e:A->B->B)) (x INSERT b)) /\
                  y = group_mul G u w`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_GROUP_SETMUL] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product r (G,e) j (module_span r (G,e) (x INSERT b)) SUBSET
    group_setmul G {(e:A->B->B) c x | c IN ring_carrier r}
     (module_ideal_product r (G,e) j (module_span r (G,e) b))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN ASM_SIMP_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `z:B`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[IN_GROUP_SETMUL; IN_ELIM_THM] THEN
    SUBGOAL_THEN `(z:B) IN group_carrier G /\ (a:A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`(e:A->B->B) (ring_mul r a c) x`; `(e:A->B->B) a z`] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `ring_mul r a c:A` THEN ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_REWRITE_TAC[];
      MODULE_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `group_setmul G n {(e:A->B->B) c x | c IN ring_carrier r}` o
    check (can (find_term ((=) `ring_1 (r:A ring)`)) o concl)) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (is_forall o concl) o
      check (can (find_term ((=) `group_mul (G:B group)`)) o concl)) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `(w:B) IN group_setmul G {(e:A->B->B) c x | c IN ring_carrier r}
       (module_ideal_product r (G,e) j (module_span r (G,e) b))`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_GROUP_SETMUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:B` (X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`group_mul G u v:B`; `t:B`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`u:B`; `v:B`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_MESON_TAC[SUBSET]];
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!s t. s subgroup_of (G:B group) /\ t subgroup_of G
          ==> s SUBSET group_setmul G s t /\ t SUBSET group_setmul G s t`
  (LABEL_TAC "pad") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_GROUP_SETMUL] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THENL
     [MAP_EVERY EXISTS_TAC [`y:B`; `group_id G:B`];
      MAP_EVERY EXISTS_TAC [`group_id G:B`; `y:B`]] THEN
    ASM_SMT_TAC[subgroup_of; SUBSET; GROUP_MUL_LID; GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul G n {(e:A->B->B) c x | c IN ring_carrier r} subgroup_of G /\
    group_setmul G n {(e:A->B->B) c x | c IN j} subgroup_of G /\
    n subgroup_of G /\ {(e:A->B->B) c x | c IN ring_carrier r} subgroup_of G /\
    {(e:A->B->B) c x | c IN j} subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN module_span r (G,e) (x INSERT b)
        ==> (e:A->B->B) a y IN
            group_setmul G n {(e:A->B->B) c x | c IN ring_carrier r}`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(z:B) IN group_carrier G` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
        MATCH_MP MODULE_SPAN_CLOSED) THEN
      EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(e:A->B->B) a (e c x) IN {e c x | c IN ring_carrier r}`
    MP_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `ring_mul r a c:A` THEN
      ASM_SIMP_TAC[RING_MUL] THEN CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL th)) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:B) IN s ==> x IN t`) THEN
      USE_THEN "pad" (MP_TAC o SPECL
       [`n:B->bool`; `{(e:A->B->B) c x | c IN ring_carrier r}`]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->B->B) a x IN group_setmul G n {(e:A->B->B) c x | c IN j}`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `x:B` o check (can (find_term
     ((=) `module_ideal_product:A ring->B group#(A->B->B)->(A->bool)->
                                (B->bool)->B->bool`)) o concl) o
     check (is_forall o concl)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `w:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "xuw"))))) THEN
    SUBGOAL_THEN `(u:B) IN group_carrier G /\ (w:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET];
        FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
          MATCH_MP MODULE_SPAN_CLOSED) THEN
        EXISTS_TAC `{(e:A->B->B) a y | a,y | a IN j /\
                     y IN module_span r (G,e) (x INSERT b)}` THEN
        REWRITE_TAC[GSYM MODULE_IDEAL_PRODUCT_PAIR] THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    REMOVE_THEN "xuw" (fun th ->
      SUBGOAL_THEN `(e:A->B->B) a x = group_mul G (e a u) (e a w)`
      SUBST1_TAC THENL [REWRITE_TAC[th] THEN MODULE_ASM_SIMP_TAC[];
                        ALL_TAC]) THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE `!s. s SUBSET t /\ (x:B) IN s ==> x IN t`) THEN
      EXISTS_TAC `n:B->bool` THEN CONJ_TAC THENL
       [USE_THEN "pad" (MP_TAC o SPECL
         [`n:B->bool`; `{(e:A->B->B) c x | c IN j}`]) THEN
        ASM_SIMP_TAC[];
        FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
          GEN_REWRITE_RULE I [SUBMODULE_PAIR] o
          check ((=) `submodule r (G,(e:A->B->B)) n` o concl)) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_ideal_product r (G,e) j (module_span r (G,e) (x INSERT b))
      SUBSET {y | y IN group_carrier G /\
                  (e:A->B->B) a y IN group_setmul G n {e c x | c IN j}}`
    MP_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `w:B`) THEN ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_SMUL_PREIMAGE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:A`; `y:B`] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier r /\ (y:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
        MATCH_MP MODULE_SPAN_CLOSED) THEN
      EXISTS_TAC `(x:B) INSERT b` THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->B->B) a (e c y) = e c (e a y)` SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:A->B->B) a y IN
      group_setmul G n {(e:A->B->B) c x | c IN ring_carrier r}`
    MP_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `(e:A->B->B) a`)) (concl th) &&
        can (find_term ((=) `x INSERT (b:B->bool)`)) (concl th))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[IN_GROUP_SETMUL; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `u':B` (X_CHOOSE_THEN `v':B` MP_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) (LABEL_TAC "ay"))) THEN
    SUBGOAL_THEN `(u':B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`(e:A->B->B) c u'`; `(e:A->B->B) (ring_mul r c d) x`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
          GEN_REWRITE_RULE I [SUBMODULE_PAIR] o
          check ((=) `submodule r (G,(e:A->B->B)) n` o concl)) THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `ring_mul r c d:A` THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_RMUL];
      REMOVE_THEN "ay" SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      MODULE_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_GROUP_SETMUL; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u2:B` (X_CHOOSE_THEN `q:B` MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) (LABEL_TAC "ax"))) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier r /\ (u2:B) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SMT_TAC[SUBMODULE_IMP_SUBSET; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->B->B) (ring_sub r a c) x = u2` ASSUME_TAC THENL
   [MODULE_ASM_SIMP_TAC[MODULE_SUB_SMUL] THEN
    REMOVE_THEN "ax" SUBST1_TAC THEN
    SUBGOAL_THEN `(e:A->B->B) c x IN group_carrier G` ASSUME_TAC THENL
     [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                 GROUP_MUL_RID; GROUP_INV];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul r (ring_sub r a c) a:A` THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_RULE
     `ring_sub r (ring_mul r (ring_sub r a c) a) (ring_1 r) =
      ring_sub r
       (ring_mul r (ring_sub r a (ring_1 r)) (ring_add r a (ring_1 r)))
                 (ring_mul r c a):A`] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_RMUL; RING_ADD; RING_1];
    ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN module_span r (G,(e:A->B->B)) (x INSERT b)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o
      MATCH_MP MODULE_SPAN_CLOSED) THEN
    EXISTS_TAC `(x:B) INSERT b` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->B->B) a y IN
    group_setmul G n {(e:A->B->B) c x | c IN ring_carrier r}`
  MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `(e:A->B->B) a`)) (concl th) &&
      can (find_term ((=) `x INSERT (b:B->bool)`)) (concl th))) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IN_GROUP_SETMUL; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u3:B` (X_CHOOSE_THEN `v3:B` MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  SUBGOAL_THEN `(u3:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->B->B) (ring_mul r (ring_sub r a c) a) y =
    group_mul G (e (ring_sub r a c) u3) (e d u2)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_sub r a c) (e a y)` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL th)) THEN
      ASM_SIMP_TAC[RING_SUB];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `group_mul G ((e:A->B->B) (ring_sub r a c) u3)
                  (e (ring_sub r a c) (e d x))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_MUL th)) THEN
      ASM_SIMP_TAC[RING_SUB] THEN MODULE_ASM_SIMP_TAC[];
      ALL_TAC] THEN
    AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS `(e:A->B->B) d (e (ring_sub r a c) x)` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
      ASM_SIMP_TAC[RING_SUB];
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [SUBMODULE_PAIR] o
      check ((=) `submodule r (G,(e:A->B->B)) n` o concl)) THEN
    ASM_SIMP_TAC[RING_SUB]]);;

let MODULE_DETERMINANT_TRICK = prove
 (`!r G (e:A->B->B) j.
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        ring_ideal r j /\
        module_ideal_product r (G,e) j (group_carrier G) = group_carrier G
        ==> ?a. a IN ring_carrier r /\ ring_sub r a (ring_1 r) IN j /\
                !x. x IN group_carrier G ==> e a x = group_id G`,
  REWRITE_TAC[finitely_generated_module] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                 `s:B->bool`; `{group_id G:B}`]
    MODULE_DETERMINANT_TRICK_RELATIVE) THEN
  ASM_SIMP_TAC[SUBMODULE_TRIVIAL; GROUP_SETMUL_LID; SUBSET_REFL; IN_SING]);;

let MODULE_NAKAYAMA = prove
 (`!r G (e:A->B->B) j n.
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        ring_ideal r j /\
        (!a. a IN j ==> ring_unit r (ring_add r (ring_1 r) a)) /\
        submodule r (G,e) n /\
        group_setmul G n (module_ideal_product r (G,e) j (group_carrier G)) =
        group_carrier G
        ==> n = group_carrier G`,
  REWRITE_TAC[finitely_generated_module] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                 `s:B->bool`; `n:B->bool`]
    MODULE_DETERMINANT_TRICK_RELATIVE) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit r (a:A)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_sub r a (ring_1 r):A`) THEN
    ASM_SIMP_TAC[RING_RULE
     `ring_add r (ring_1 r) (ring_sub r a (ring_1 r)):A = a`];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `x = (e:A->B->B) (ring_inv r a) (e a x)` SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_mul r (ring_inv r a) a) x` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LINV] THEN MODULE_ASM_SIMP_TAC[];
      FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL th)) THEN
      ASM_SIMP_TAC[RING_INV]];
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [SUBMODULE_PAIR] o
      check ((=) `submodule r (G,(e:A->B->B)) n` o concl)) THEN
    ASM_SIMP_TAC[RING_INV]]);;

let MODULE_NAKAYAMA_JACOBSON_RADICAL = prove
 (`!r G (e:A->B->B) j n.
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        ring_ideal r j /\ j SUBSET jacobson_radical r /\
        submodule r (G,e) n /\
        group_setmul G n (module_ideal_product r (G,e) j (group_carrier G)) =
        group_carrier G
        ==> n = group_carrier G`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_NAKAYAMA THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`; `j:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:A) IN jacobson_radical r` MP_TAC THENL
   [ASM SET_TAC[]; REWRITE_TAC[IN_JACOBSON_RADICAL]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `ring_neg r (ring_1 r):A`)) THEN
  ASM_SIMP_TAC[RING_NEG; RING_1] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_TERM_TAC THEN
  UNDISCH_TAC `(a:A) IN ring_carrier r` THEN CONV_TAC RING_RULE);;

(* Nakayama's lemma for one element a of the Jacobson radical and submodules *)
(* n of k with k finitely generated: if k = n + ak, then n = k.              *)
let MODULE_NAKAYAMA_JACOBSON = prove
 (`!r G (e:A->B->B) k n a.
        module r (G,e) /\ submodule r (G,e) k /\ submodule r (G,e) n /\
        finitely_generated_module r (subgroup_generated G k,e) /\
        n SUBSET k /\ a IN jacobson_radical r /\
        (!x. x IN k ==> ?y z. y IN n /\ z IN k /\ x = group_mul G y (e a z))
        ==> n = k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(k:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `module r (subgroup_generated G (k:B->bool),(e:A->B->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (k:B->bool)`;
                 `e:A->B->B`; `jacobson_radical(r:A ring)`; `n:B->bool`]
         MODULE_NAKAYAMA_JACOBSON_RADICAL) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET_REFL;
               RING_IDEAL_JACOBSON_RADICAL;
               SUBMODULE_OF_SUBGROUP_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GROUP_SETMUL_SUBGROUP_GENERATED] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `group_setmul G (k:B->bool) k` THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SETMUL_MONO THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_SUBSET THEN
      ASM_SIMP_TAC[RING_IDEAL_JACOBSON_RADICAL; SUBSET_REFL;
                   SUBMODULE_OF_SUBGROUP_GENERATED];
      ASM_SIMP_TAC[GROUP_SETMUL_SUBGROUP; SUBSET_REFL]];
    REWRITE_TAC[group_setmul; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`y:B`; `(e:A->B->B) a z`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
    ASM_SIMP_TAC[RING_IDEAL_JACOBSON_RADICAL;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP]]);;

let MODULE_NAKAYAMA_TRIVIAL = prove
 (`!r G (e:A->B->B) j.
        module r (G,e) /\ finitely_generated_module r (G,e) /\
        ring_ideal r j /\
        (!a. a IN j ==> ring_unit r (ring_add r (ring_1 r) a)) /\
        module_ideal_product r (G,e) j (group_carrier G) = group_carrier G
        ==> trivial_group G`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[trivial_group] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULE_NAKAYAMA THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`; `j:A->bool`] THEN
  ASM_SIMP_TAC[SUBMODULE_TRIVIAL; GROUP_SETMUL_LID; SUBSET_REFL]);;

let MODULE_NAKAYAMA_LOCAL = prove
 (`!r G (e:A->B->B) n.
        local_ring r /\ module r (G,e) /\ finitely_generated_module r (G,e) /\
        submodule r (G,e) n /\
        group_setmul G n
         (module_ideal_product r (G,e)
           {a | a IN ring_carrier r /\ ~ring_unit r a} (group_carrier G)) =
        group_carrier G
        ==> n = group_carrier G`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_NAKAYAMA THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `e:A->B->B`;
    `{a:A | a IN ring_carrier r /\ ~ring_unit r a}`] THEN
  ASM_REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS; IN_ELIM_THM] THEN
  ASM_MESON_TAC[LOCAL_RING_UNIT_ADD_NONUNIT]);;

(* ------------------------------------------------------------------------- *)
(* The torsion submodule: the elements that some regular scalar (one that is *)
(* not a zero divisor of r) sends to 0. It is a submodule over every ring,   *)
(* and over an integral domain the regular scalars are the nonzero ones. The *)
(* span of an independent set meets the torsion in 0, so a module with a     *)
(* basis is torsion-free; the torsion of a finitely generated module over an *)
(* integral domain is killed by one nonzero scalar.                          *)
(* ------------------------------------------------------------------------- *)

let module_torsion = new_definition
 `module_torsion (r:A ring) (M:B group#(A->B->B)) =
        {x | x IN group_carrier(FST M) /\
             ?a. ring_regular r a /\ SND M a x = group_id(FST M)}`;;

let MODULE_TORSION_PAIR = prove
 (`!r G (e:A->B->B).
        module_torsion r (G,e) =
        {x | x IN group_carrier G /\
             ?a. ring_regular r a /\ e a x = group_id G}`,
  REWRITE_TAC[module_torsion]);;

let MODULE_TORSION_INTEGRAL_DOMAIN = prove
 (`!r (M:B group#(A->B->B)).
        integral_domain r
        ==> module_torsion r M =
            {x | x IN group_carrier(FST M) /\
                 ?a. a IN ring_carrier r /\ ~(a = ring_0 r) /\
                     SND M a x = group_id(FST M)}`,
  SIMP_TAC[module_torsion; INTEGRAL_DOMAIN_REGULAR; CONJ_ASSOC]);;

let SUBMODULE_MODULE_TORSION = prove
 (`!r (M:B group#(A->B->B)).
        module r M ==> submodule r M (module_torsion r M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[submodule; subgroup_of; module_torsion; SUBSET; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`c:A`; `x:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_REGULAR_IN_CARRIER) THEN
    CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; EXISTS_TAC `a:A`] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `(e:A->B->B) c (e a x)` THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_SMUL_SYM) THEN
      ASM_REWRITE_TAC[];
      MODULE_ASM_SIMP_TAC[]]] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_ID] THEN EXISTS_TAC `ring_1 r:A` THEN
    REWRITE_TAC[RING_REGULAR_1] THEN MODULE_ASM_SIMP_TAC[GROUP_ID; RING_1];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_REGULAR_IN_CARRIER) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN EXISTS_TAC `a:A` THEN
    ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[GROUP_INV_ID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN EXISTS_TAC `ring_mul r a b:A` THEN
  ASM_SIMP_TAC[RING_REGULAR_MUL] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r /\ (b:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_REGULAR_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->B->B) (ring_mul r a b) x = group_id G /\
    e (ring_mul r a b) y = group_id G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_mul r b a) x` THEN CONJ_TAC THENL
       [AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[RING_MUL_SYM];
        MODULE_ASM_SIMP_TAC[]];
      MODULE_ASM_SIMP_TAC[]];
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_MUL th; GROUP_MUL_LID; GROUP_ID;
                   RING_MUL])]);;

(* The quotient of a module by its torsion is torsion-free: its only torsion *)
(* element is its zero, the coset module_torsion r M.                        *)
let MODULE_TORSION_QUOTIENT_MODULE_TORSION = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> module_torsion r
             (quotient_module M (module_torsion r M)) =
            {module_torsion r M}`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = module_torsion r (G:B group,e:A->B->B)` THEN
  SUBGOAL_THEN `submodule r (G:B group,e:A->B->B) t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_TORSION]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(t:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[quotient_module; module_torsion] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_SING; IN_ELIM_THM] THEN
  X_GEN_TAC `c:B->bool` THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_REGULAR_IN_CARRIER) THEN
      UNDISCH_TAC
       `group_setmul G t (IMAGE ((e:A->B->B) a) (right_coset G t x)) = t` THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(e:A->B->B) a x IN group_carrier G` ASSUME_TAC THENL
       [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP] THEN
      EXPAND_TAC "t" THEN REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_REGULAR_IN_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_mul r b a:A` THEN
      ASM_SIMP_TAC[RING_REGULAR_MUL] THEN MODULE_ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `right_coset G t (group_id G:B) = t` ASSUME_TAC THENL
       [ASM_MESON_TAC[RIGHT_COSET_ID; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `group_id G:B` THEN ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
      EXISTS_TAC `ring_1 r:A` THEN
      REWRITE_TAC[RING_REGULAR_1] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [GSYM(ASSUME
       `right_coset G t (group_id G:B) = t`)] THEN
      ASM_SIMP_TAC[GROUP_ID; RING_1] THEN MODULE_ASM_SIMP_TAC[GROUP_ID]]);;

let MODULE_TORSION_FREE_SMUL_CANCEL = prove
 (`!r (M:B group#(A->B->B)) a x y.
        module r M /\ module_torsion r M = {group_id(FST M)} /\
        ring_regular r a /\
        x IN group_carrier(FST M) /\ y IN group_carrier(FST M) /\
        SND M a x = SND M a y
        ==> x = y`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; module_torsion] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `a:A`; `x:B`; `y:B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_REGULAR_IN_CARRIER) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_div G x y:B` o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
  ASM_SIMP_TAC[GROUP_DIV; GROUP_DIV_EQ_ID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN EXISTS_TAC `a:A` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL_DIV) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN MODULE_NORM_TAC[GROUP_DIV_REFL]);;

let MODULE_TORSION_RING_MODULE = prove
 (`!r:A ring. module_torsion r (ring_module r) = {ring_0 r}`,
  GEN_TAC THEN
  REWRITE_TAC[ring_module; module_torsion; FST; SND; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `x:A` THEN EQ_TAC THENL
   [REWRITE_TAC[ring_regular; ring_zerodivisor] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_0] THEN
    EXISTS_TAC `ring_1(r:A ring)` THEN
    SIMP_TAC[RING_REGULAR_1; RING_MUL_RZERO; RING_1]]);;

let MODULE_TORSION_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool).
        module_torsion r (free_module r k) =
        {group_id(FST(free_module r k))}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FREE_MODULE_ALT; FST] THEN
  REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `x:K->A` THEN EQ_TAC THENL
   [REWRITE_TAC[SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RESTRICTION_EXTENSION]) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `!i. i IN k ==> (x:K->A) i = ring_0 r` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_regular; ring_zerodivisor]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[RESTRICTION_UNIQUE];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID] THEN
    EXISTS_TAC `ring_1 r:A` THEN
    REWRITE_TAC[SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; RING_REGULAR_1] THEN
    SIMP_TAC[RESTRICTION; RING_MUL_LID; RING_0]]);;

let MODULE_TORSION_QUOTIENT_RING = prove
 (`!(r:A ring) a.
        ring_regular r a
        ==> module_torsion r
             (quotient_module (ring_module r) (ideal_generated r {a})) =
            group_carrier
             (FST(quotient_module (ring_module r) (ideal_generated r {a})))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_REGULAR_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                 `ring_mul r:A->A->A`; `ideal_generated r {a:A}`; `a:A`]
    QUOTIENT_MODULE_SMUL_TRIVIAL) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  REWRITE_TAC[SUBMODULE_RING_MODULE; RING_IDEAL_IDEAL_GENERATED] THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ring_divides] THEN
    ASM_SIMP_TAC[RING_MUL] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_module; quotient_module; FST; SND] THEN DISCH_TAC THEN
  REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `c:A->bool` THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `a:A` THEN ASM_SIMP_TAC[]);;

let MODULE_TORSION_SUM_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        (!i. i IN k ==> module r (M i) /\
                        module_torsion r (M i) = group_carrier(FST(M i)))
        ==> module_torsion r (sum_module k M) =
            group_carrier(FST(sum_module k M))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`] THEN
  REWRITE_TAC[sum_module; FST; SND; ETA_AX] THEN DISCH_TAC THEN
  REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:K->B` THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[SUM_GROUP_CLAUSES]) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> ?a. ring_regular r a /\
                (e:K->A->B->B) i a (x i) = group_id(G i)`
  MP_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o
      check (free_in `module_torsion:A ring->B group#(A->B->B)->B->bool` o
             concl)) THEN
    ASM_REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `(x:K->B) i` o CONJUNCT2) THEN
    ASM_SIMP_TAC[];
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM]] THEN
  X_GEN_TAC `a:K->A` THEN DISCH_TAC THEN
  ABBREV_TAC `s = {i:K | i IN k /\ ~((x:K->B) i = group_id(G i))}` THEN
  EXISTS_TAC `ring_product r s (a:K->A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_CLOSED THEN
    REWRITE_TAC[RING_REGULAR_1] THEN
    CONJ_TAC THENL [MESON_TAC[RING_REGULAR_MUL]; ALL_TAC] THEN
    EXPAND_TAC "s" THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_GROUP_CLAUSES; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `module r ((G:K->B group) i,(e:K->A->B->B) i) /\
                (a:K->A) i IN ring_carrier r /\
                (x:K->B) i IN group_carrier(G i)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_REGULAR_IN_CARRIER]; ALL_TAC] THEN
  ASM_CASES_TAC `(x:K->B) i = group_id(G i)` THENL
   [ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[RING_PRODUCT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:K->A`; `{i:K}`; `s:K->bool`]
    RING_DIVIDES_PRODUCT_SUBSET) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "s" THEN ASM_REWRITE_TAC[SING_SUBSET; IN_ELIM_THM];
    ASM_SIMP_TAC[RING_PRODUCT_SING]] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_mul r ((a:K->A) i) d = ring_mul r d (a i)` SUBST1_TAC
  THENL [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
  MODULE_ASM_SIMP_TAC[]);;

let ISOMORPHIC_QUOTIENT_MODULE_TORSION = prove
 (`!r (M:B group#(A->B->B)) (P:C group#(A->C->C)) (N:D group#(A->D->D)).
        module r M /\
        module_torsion r P = {group_id(FST P)} /\
        module_torsion r N = group_carrier(FST N) /\
        isomorphic_module r (M,prod_module P N)
        ==> isomorphic_module r (quotient_module M (module_torsion r M),P)`,
  let incross = prove
   (`!(p:C#D) s t. p IN s CROSS t <=> FST p IN s /\ SND p IN t`,
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS]) in
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `P:C group`; `d:A->C->C`;
    `H:D group`; `f:A->D->D`] THEN
  SUBGOAL_THEN
   `module r (G:B group,e:A->B->B) /\
    isomorphic_module r
     ((G,e),prod_module (P:C group,d:A->C->C) (H:D group,f:A->D->D))
    ==> module r (P,d) /\ module r (H,f)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM MODULE_PROD_MODULE; MODULE_ISOMORPHIC_IMAGE];
    MATCH_MP_TAC(TAUT
     `(m /\ p /\ n /\ t /\ t' /\ i ==> c)
      ==> (m /\ i ==> p /\ n) ==> m /\ t /\ t' /\ i ==> c`)] THEN
  REWRITE_TAC[prod_module; ISOMORPHIC_MODULE_PAIR; LAMBDA_PAIR] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `g:B->C#D` MP_TAC)))))) THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_GROUP_ISOMORPHISM] THEN
  REWRITE_TAC[module_homomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G
         ==> FST((g:B->C#D) x) IN group_carrier P /\
             SND(g x) IN group_carrier H) /\
    g(group_id G) = (group_id P,group_id H) /\
    (!x y. x IN group_carrier G /\ y IN group_carrier G /\ g x = g y
           ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_isomorphism (G,prod_group P H) (g:B->C#D)` THEN
    REWRITE_TAC[GROUP_ISOMORPHISM; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE; PROD_GROUP; incross] THEN
    SIMP_TAC[] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel (G,P) (FST o (g:B->C#D)) =
    module_torsion (r:A ring) (G,(e:A->B->B))`
  (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[group_kernel; module_torsion; EXTENSION; IN_ELIM_THM;
                o_THM] THEN
    X_GEN_TAC `x:B` THEN ASM_CASES_TAC `(x:B) IN group_carrier G` THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `SND((g:B->C#D) x) IN module_torsion (r:A ring) (H,f)`
      MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_REGULAR_IN_CARRIER) THEN
      EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MODULE_ASM_SIMP_TAC[GROUP_ID; PAIR_EQ];
      DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_REGULAR_IN_CARRIER) THEN
      SUBGOAL_THEN `FST((g:B->C#D) x) IN module_torsion (r:A ring) (P,d)`
      MP_TAC THENL
       [ALL_TAC; ASM_REWRITE_TAC[IN_SING]] THEN
      REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
      EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `x:B`] o
        check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC FIRST_MODULE_EPIMORPHISM_THEOREM THEN
  ASM_REWRITE_TAC[module_epimorphism; module_homomorphism; o_THM] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `prod_group (P:C group) (H:D group)` THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_FST];
    MATCH_MP_TAC GROUP_EPIMORPHISM_COMPOSE THEN
    EXISTS_TAC `prod_group (P:C group) (H:D group)` THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_EPIMORPHISM; GROUP_EPIMORPHISM_FST]]);;

let MODULE_SPAN_INDEPENDENT_INTER_TORSION = prove
 (`!r G (e:A->B->B) b.
        module r (G,e) /\ module_independent r (G,e) b
        ==> module_span r (G,e) b INTER module_torsion r (G,e) =
            {group_id G}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; module_torsion; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_SPAN_CLOSED) THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN EXISTS_TAC `ring_1 r:A` THEN
    MODULE_ASM_SIMP_TAC[RING_1; RING_REGULAR_1]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_REGULAR_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`; `x:B`]
    MODULE_SPAN_FINITARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!y:B. y IN t ==> y IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:B->bool`]
    MODULE_SPAN_FREE_MODULE_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  DISCH_THEN(fun th -> UNDISCH_TAC
    `(x:B) IN module_span r (G,(e:A->B->B)) t` THEN REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_IMAGE; CONJUNCT1 FREE_MODULE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->A`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `module_independent r (G,(e:A->B->B)) t` MP_TAC THENL
   [ASM_SMT_TAC[MODULE_INDEPENDENT_MONO]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`t:B->bool`; `\y. ring_mul r (a:A) ((c:B->A) y)`] o
   CONJUNCT2 o GEN_REWRITE_RULE I [module_independent]) THEN
  ASM_SIMP_TAC[SUBSET_REFL; RING_MUL] THEN
  SUBGOAL_THEN
   `!y. y IN t ==> (ring_mul r a ((c:B->A) y) = ring_0 r <=> c y = ring_0 r)`
   (fun th -> SIMP_TAC[th]) THENL
   [ASM_MESON_TAC[ring_regular; ring_zerodivisor; RING_MUL_RZERO];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ_ID THEN
    MODULE_ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`G:B group`; `G:B group`; `(e:A->B->B) a`; `t:B->bool`;
                 `\y. (e:A->B->B) (c y) y`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`; `e:A->B->B`] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_REWRITE_TAC[];
      MODULE_ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[o_THM] THEN
  MODULE_ASM_SIMP_TAC[]);;

let MODULE_BASIS_TORSION_FREE = prove
 (`!(r:A ring) G (e:A->B->B) s.
        module r (G,e) /\ module_basis r (G,e) s
        ==> module_torsion r (G,e) = {group_id G}`,
  REWRITE_TAC[module_basis; FST] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
    MODULE_SPAN_INDEPENDENT_INTER_TORSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[module_torsion; FST; EXTENSION; IN_INTER; IN_ELIM_THM] THEN
  GEN_TAC THEN CONV_TAC TAUT);;

let FINITELY_GENERATED_MODULE_TORSION_ANNIHILATOR = prove
 (`!r G (e:A->B->B).
        integral_domain r /\ module r (G,e) /\
        finitely_generated_module r (G,e)
        ==> ?a. a IN ring_carrier r /\ ~(a = ring_0 r) /\
                !x. x IN module_torsion r (G,e) ==> e a x = group_id G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FINITELY_GENERATED_MODULE_PAIR] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `g:B->bool`]
    MODULE_SPAN_INDEPENDENT_MULTIPLE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:B->bool`; `d:A`] THEN STRIP_TAC THEN
  EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
    MODULE_SPAN_INDEPENDENT_INTER_TORSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(e:A->B->B) d x` o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[IN_INTER; IN_SING] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(x:B) IN module_torsion r (G,(e:A->B->B))` THEN
    SIMP_TAC[MODULE_TORSION_PAIR; IN_ELIM_THM];
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
      SUBMODULE_MODULE_TORSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP IN_SUBMODULE_SMUL) THEN
    REWRITE_TAC[SND] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* If every element of a finitely generated module over an integral domain   *)
(* has a nonzero multiple in the submodule n, then one nonzero scalar takes  *)
(* the whole module into n.                                                  *)
let FINITELY_GENERATED_TORSION_QUOTIENT_ANNIHILATOR = prove
 (`!r G (e:A->B->B) n.
        integral_domain r /\ module r (G,e) /\
        finitely_generated_module r (G,e) /\ submodule r (G,e) n /\
        (!x. x IN group_carrier G
             ==> ?a. a IN ring_carrier r /\ ~(a = ring_0 r) /\ e a x IN n)
        ==> ?a. a IN ring_carrier r /\ ~(a = ring_0 r) /\
                !x. x IN group_carrier G ==> e a x IN n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(n:B->bool) subgroup_of G /\ n normal_subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP];
      ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
    `FST(quotient_module (G:B group,e:A->B->B) n)`;
    `SND(quotient_module (G:B group,e:A->B->B) n)`]
    FINITELY_GENERATED_MODULE_TORSION_ANNIHILATOR) THEN
  REWRITE_TAC[PAIR] THEN
  SUBGOAL_THEN
   `module_torsion r (quotient_module (G:B group,e:A->B->B) n) =
    group_carrier(FST(quotient_module (G,e) n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[quotient_module; FST;
                MATCH_MP MODULE_TORSION_INTEGRAL_DOMAIN
                 (ASSUME `integral_domain (r:A ring)`)] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID; QUOTIENT_GROUP] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:B->bool. x IN s ==> P x) ==> {x | x IN s /\ P x} = s`) THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
      QUOTIENT_MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITELY_GENERATED_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[quotient_module; FST; SND] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID; QUOTIENT_GROUP] THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
      QUOTIENT_MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]]);;

(* ------------------------------------------------------------------------- *)
(* Submodules, homomorphisms and spans under restriction of scalars. Along a *)
(* ring homomorphism h from r to s, submodules, homomorphisms and            *)
(* isomorphisms over s stay so over r; the span over r lies inside the span  *)
(* over s and equals it when h is onto, and then the product of h(j) and t   *)
(* over s is the product of j and t over r. If s is finitely generated as a  *)
(* module over r, a finitely generated module over s is finitely generated   *)
(* over r.                                                                   *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) G (e:C->B->B) n.
        ring_homomorphism(r,s) h /\ submodule s (G,e) n
        ==> submodule r (G,\a. e (h a)) n`,
  REWRITE_TAC[submodule; ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  MESON_TAC[]);;

let SUBMODULE_RESTRICT_SCALARS_GEN = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) n.
        ring_homomorphism(r,s) h /\ submodule s M n
        ==> submodule r (restrict_scalars h M) n`,
  REWRITE_TAC[FORALL_PAIR_THM; RESTRICT_SCALARS_PAIR] THEN
  MESON_TAC[SUBMODULE_RESTRICT_SCALARS]);;

let SUBMODULE_RESTRICT_SCALARS_EPIMORPHISM = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) n.
        ring_epimorphism(r,s) h
        ==> (submodule r (restrict_scalars h M) n <=> submodule s M n)`,
  REWRITE_TAC[restrict_scalars; submodule; ring_epimorphism; FST; SND] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
  MESON_TAC[]);;

let MODULE_HOMOMORPHISM_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) G (e:C->B->B) G' (e':C->D->D) f.
        ring_homomorphism(r,s) h /\ module_homomorphism s ((G,e),(G',e')) f
        ==> module_homomorphism r ((G,\a. e (h a)),(G',\a. e' (h a))) f`,
  REWRITE_TAC[ring_homomorphism; module_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) (N:D group#(C->D->D)) f.
        ring_homomorphism(r,s) h /\ module_homomorphism s (M,N) f
        ==> module_homomorphism r
             (restrict_scalars h M,restrict_scalars h N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; RESTRICT_SCALARS_PAIR] THEN
  SMT_TAC[MODULE_HOMOMORPHISM_RESTRICT_SCALARS]);;

let MODULE_ISOMORPHISM_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) (N:D group#(C->D->D)) f.
        ring_homomorphism(r,s) h /\ module_isomorphism s (M,N) f
        ==> module_isomorphism r
             (restrict_scalars h M,restrict_scalars h N) f`,
  REWRITE_TAC[module_isomorphism; module_isomorphisms; RESTRICT_SCALARS] THEN
  MESON_TAC[MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN]);;

let ISOMORPHIC_MODULE_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) (N:D group#(C->D->D)).
        ring_homomorphism(r,s) h /\ isomorphic_module s (M,N)
        ==> isomorphic_module r (restrict_scalars h M,restrict_scalars h N)`,
  REWRITE_TAC[isomorphic_module] THEN
  MESON_TAC[MODULE_ISOMORPHISM_RESTRICT_SCALARS]);;

let MODULE_SPAN_RESTRICT_SCALARS_SUBSET = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) t.
        ring_homomorphism(r,s) h
        ==> module_span r (restrict_scalars h M) t SUBSET module_span s M t`,
  REWRITE_TAC[FORALL_PAIR_THM; RESTRICT_SCALARS_PAIR] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:C->B->B`;
    `t:B->bool`] THEN
  DISCH_TAC THEN GEN_REWRITE_TAC RAND_CONV [MODULE_SPAN_PAIR] THEN
  REWRITE_TAC[SUBSET_INTER; MODULE_SPAN_SUBSET; SUBSET_INTERS;
              IN_ELIM_THM] THEN
  X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBMODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:C ring` THEN
  ASM_REWRITE_TAC[]);;

let MODULE_SPAN_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) t.
        ring_epimorphism(r,s) h
        ==> module_span r (restrict_scalars h M) t = module_span s M t`,
  REWRITE_TAC[FORALL_PAIR_THM; RESTRICT_SCALARS_PAIR] THEN
  REWRITE_TAC[ring_epimorphism; module_span; submodule] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `u:B->bool` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
  MESON_TAC[]);;

let MODULE_IDEAL_PRODUCT_RING_EPIMORPHISM = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) j t.
        ring_epimorphism(r,s) h
        ==> module_ideal_product s M (IMAGE h j) t =
            module_ideal_product r (restrict_scalars h M) j t`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_ideal_product; RESTRICT_SCALARS] THEN
  ASM_SIMP_TAC[MODULE_SPAN_RESTRICT_SCALARS] THEN
  AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
  MESON_TAC[]);;

(* If b spans s as a module over r and c spans M over s, the products x y    *)
(* for x in b and y in c span M over r.                                      *)
let MODULE_SPAN_RESTRICT_SCALARS_PRODUCT = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)) b c.
        ring_homomorphism(r,s) h /\ module s M /\
        module_span r (algebra_module (r,s) h) b = ring_carrier s /\
        module_span s M c = group_carrier(FST M)
        ==> module_span r (restrict_scalars h M)
             {SND M x y | x IN b /\ y IN c} =
            group_carrier(FST M)`,
  let lemma = prove
     (`!r s (h:A->B) (M:C group#(B->C->C)) b c.
          ring_homomorphism(r,s) h /\ module s M /\
          b SUBSET ring_carrier s /\
          module_span r (algebra_module (r,s) h) b = ring_carrier s /\
          c SUBSET group_carrier(FST M) /\
          module_span s M c = group_carrier(FST M)
          ==> module_span r (restrict_scalars h M)
               {SND M x y | x IN b /\ y IN c} =
              group_carrier(FST M)`,
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND; RESTRICT_SCALARS_PAIR] THEN
    MAP_EVERY X_GEN_TAC
     [`r:A ring`; `s:B ring`; `h:A->B`; `G:C group`; `e:B->C->C`;
      `b:B->bool`; `c:C->bool`] THEN
    REWRITE_TAC[algebra_module; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `module (r:A ring) (G:C group,\a. (e:B->C->C) ((h:A->B) a))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `S = module_span (r:A ring) (G:C group,\a. (e:B->C->C) ((h:A->B) a))
            {e x y | x IN b /\ y IN c}` THEN
    SUBGOAL_THEN
     `submodule (r:A ring) (G:C group,\a. (e:B->C->C) ((h:A->B) a)) S`
    ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:C group`; `\a. (e:B->C->C) ((h:A->B) a)`;
                   `S:C->bool`] SUBMODULE_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x y. x IN ring_carrier s /\ y IN c ==> (e:B->C->C) x y IN S`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_carrier s SUBSET
        {x | x IN ring_carrier s /\ !y. y IN c ==> (e:B->C->C) x y IN S}`
      MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
      FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
        check (fun th -> is_eq(concl th) &&
                         rand(concl th) = `ring_carrier(s:B ring)`)) THEN
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
       [REWRITE_TAC[submodule; subgroup_of; RING_ADDITIVE_GROUP; SUBSET;
                    IN_ELIM_THM] THEN
        RULE_ASSUM_TAC(REWRITE_RULE
         [ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
        REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
        MODULE_NORM_TAC[];
        REWRITE_TAC[RING_ADDITIVE_GROUP; SUBSET; IN_INTER; IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN
        MP_TAC(ISPECL [`r:A ring`; `G:C group`; `\a. (e:B->C->C) ((h:A->B) a)`;
                       `{(e:B->C->C) x y | x IN b /\ y IN c}`]
                      MODULE_SPAN_SUPERSET_GEN) THEN
        REWRITE_TAC[SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`s:B ring`; `G:C group`; `e:B->C->C`]
            MODULE_SMUL) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
          ASM_SMT_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x z. x IN ring_carrier s /\ z IN S ==> (e:B->C->C) x z IN S`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `!x. x IN ring_carrier s
            ==> S SUBSET {z | z IN group_carrier G /\ (e:B->C->C) x z IN S}`
      MP_TAC THENL
       [ALL_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
        check (fun th -> is_eq(concl th) && rand(concl th) = `S:C->bool`)) THEN
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
       [REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
        RULE_ASSUM_TAC(REWRITE_RULE
         [ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
        MODULE_NORM_TAC[];
        REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `z:C` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:B) IN ring_carrier s /\ (y:C) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `(b:B->bool) SUBSET ring_carrier s`;
        UNDISCH_TAC `(c:C->bool) SUBSET group_carrier G`] THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:B->C->C) x (e u y) = e (ring_mul s x u) y`
    SUBST1_TAC THENL
     [MODULE_NORM_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `c:C->bool`)) (concl th) &&
        is_forall(concl th))) THEN
      ASM_SIMP_TAC[RING_MUL]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_carrier G SUBSET (S:C->bool)` ASSUME_TAC THENL
     [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
        check (fun th ->
        is_eq(concl th) && rand(concl th) = `group_carrier(G:C group)` &&
        can (find_term ((=) `c:C->bool`)) (concl th))) THEN
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
       [REWRITE_TAC[submodule] THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
        MAP_EVERY EXISTS_TAC [`r:A ring`; `\a. (e:B->C->C) ((h:A->B) a)`] THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `y:C` THEN STRIP_TAC THEN
        SUBGOAL_THEN `(y:C) = (e:B->C->C) (ring_1 s) y` SUBST1_TAC THENL
         [CONV_TAC SYM_CONV THEN MODULE_NORM_TAC[];
          FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            can (find_term ((=) `c:C->bool`)) (concl th) &&
            is_forall(concl th))) THEN
          ASM_REWRITE_TAC[RING_1]]];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET]) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`; `G:C group`; `e:B->C->C`;
    `b:B->bool`; `c:C->bool`] THEN
  STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[RESTRICT_SCALARS_PAIR; MODULE_SPAN_SUBSET] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `h:A->B`; `(G:C group,e:B->C->C)`;
    `ring_carrier s INTER (b:B->bool)`; `group_carrier G INTER (c:C->bool)`]
   lemma) THEN
  ASM_REWRITE_TAC[FST; SND; INTER_SUBSET; RESTRICT_SCALARS_PAIR] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `module_span r (algebra_module (r,s) (h:A->B)) b` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      REWRITE_TAC[algebra_module] THEN
      GEN_REWRITE_TAC RAND_CONV [MODULE_SPAN_RESTRICT] THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP];
      GEN_REWRITE_TAC LAND_CONV [GSYM MODULE_SPAN_RESTRICT] THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[]]);;

let FINITELY_GENERATED_MODULE_RESTRICT_SCALARS = prove
 (`!r s (h:A->B) (M:C group#(B->C->C)).
        ring_homomorphism(r,s) h /\
        finitely_generated_module r (algebra_module (r,s) h) /\
        module s M /\ finitely_generated_module s M
        ==> finitely_generated_module r (restrict_scalars h M)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finitely_generated_module; ALGEBRA_MODULE; RESTRICT_SCALARS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `c:C->bool` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `{SND (M:C group#(B->C->C)) x y | x IN b /\ y IN c}` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`SND(M:C group#(B->C->C))`; `b:B->bool`;
                   `\x:B. (c:C->bool)`] FINITE_PRODUCT_DEPENDENT) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_GEN) THEN
    ASM SET_TAC[];
    MATCH_MP_TAC MODULE_SPAN_RESTRICT_SCALARS_PRODUCT THEN
    EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Semilinear maps. An h-semilinear map f from a module M over r to a module *)
(* N over s, additive with f(a x) = h(a) f(x), is a module homomorphism from *)
(* M to restrict_scalars h N. Composites are semilinear along the composite, *)
(* and a ring homomorphism q of algebras over a square of rings,             *)
(* q o h = h' o p on r, is p-semilinear between the algebra modules.         *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS = prove
 (`!r (h:A->C) (M:B group#(A->B->B)) (N:D group#(C->D->D)) f.
        module_homomorphism r (M,restrict_scalars h N) f <=>
        group_homomorphism (FST M,FST N) f /\
        !a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
              ==> f(SND M a x) = SND N (h a) (f x)`,
  REWRITE_TAC[module_homomorphism; RESTRICT_SCALARS]);;

let MODULE_HOMOMORPHISM_RESTRICT_SCALARS_COMPOSE = prove
 (`!r s (h:A->C) (k:C->E) (M:B group#(A->B->B)) (N:D group#(C->D->D))
     (P:F group#(E->F->F)) f g.
        ring_homomorphism(r,s) h /\
        module_homomorphism r (M,restrict_scalars h N) f /\
        module_homomorphism s (N,restrict_scalars k P) g
        ==> module_homomorphism r (M,restrict_scalars (k o h) P) (g o f)`,
  REWRITE_TAC[MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS; o_THM] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; group_homomorphism; SUBSET;
                FUN_IN_IMAGE]);;

let MODULE_HOMOMORPHISM_ALGEBRA_MODULE_SEMILINEAR = prove
 (`!r s (r':K ring) s' (h:A->C) (h':K->L) (p:A->K) (q:C->L).
        ring_homomorphism(r,s) h /\ ring_homomorphism(s,s') q /\
        (!a. a IN ring_carrier r ==> q(h a) = h'(p a))
        ==> module_homomorphism r
             (algebra_module (r,s) h,
              restrict_scalars p (algebra_module (r',s') h')) q`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS; algebra_module] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP;
               RING_ADDITIVE_GROUP] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_MUL th) o lhand o snd)) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let MODULE_SPAN_SEMILINEAR_IMAGE_SUBSET = prove
 (`!r r' (g:A->C) (M:B group#(A->B->B)) (N:D group#(C->D->D)) (f:B->D) s.
        ring_homomorphism(r,r') g /\ module r M /\
        module_homomorphism r (M,restrict_scalars g N) f
        ==> IMAGE f (module_span r M s) SUBSET module_span r' N (IMAGE f s)`,
  REWRITE_TAC[MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS] THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `r':C ring`; `g:A->C`; `G:B group`; `e:A->B->B`;
    `H:D group`; `d:C->D->D`; `f:B->D`; `s:B->bool`] THEN
  STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [MODULE_SPAN_PAIR] THEN
  REWRITE_TAC[SUBSET_INTER; SUBSET_INTERS; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
      MODULE_SPAN_SUBSET) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN ASM SET_TAC[];
    X_GEN_TAC `u:D->bool` THEN STRIP_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `s SUBSET {x | x IN group_carrier(G:B group) /\ (f:B->D) x IN t}
    ==> IMAGE f s SUBSET t`) THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
   [ALL_TAC;
    RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN ASM SET_TAC[]] THEN
  UNDISCH_TAC `submodule r' (H:D group,d:C->D->D) u` THEN
  REWRITE_TAC[SUBMODULE_PAIR; IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:B group`; `H:D group`; `f:B->D`; `u:D->bool`]
      SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THENL
     [MODULE_ASM_SIMP_TAC[];
      ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]]]);;

(* ------------------------------------------------------------------------- *)
(* Coordinatewise maps of free modules. free_module_map k h x = RESTRICTION  *)
(* k (h o x) applies h to each coordinate. Along a ring homomorphism h from  *)
(* r to s it is a homomorphism from free_module r k to free_module s k with  *)
(* its scalars restricted along h; it sends basis vectors to basis vectors   *)
(* and respects identities and composition.                                  *)
(* ------------------------------------------------------------------------- *)

let free_module_map = new_definition
 `free_module_map (k:K->bool) (h:A->B) (x:K->A) = RESTRICTION k (h o x)`;;

let FREE_MODULE_MAP = prove
 (`!(k:K->bool) (h:A->B) x.
        free_module_map k h x IN EXTENSIONAL k /\
        !i. i IN k ==> free_module_map k h x i = h(x i)`,
  REWRITE_TAC[free_module_map; RESTRICTION_IN_EXTENSIONAL] THEN
  SIMP_TAC[RESTRICTION; o_THM]);;

let MODULE_HOMOMORPHISM_FREE_MODULE_MAP = prove
 (`!r s (h:A->B) (k:K->bool).
        ring_homomorphism(r,s) h
        ==> module_homomorphism r
             (free_module r k,restrict_scalars h (free_module s k))
             (free_module_map k h)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS] THEN
  REWRITE_TAC[FREE_MODULE_ALT; group_homomorphism; free_module_map; o_DEF;
              SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM; IN_CARTESIAN_PRODUCT; FST; SND] THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
              RESTRICTION_EXTENSION] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  ASM_SIMP_TAC[RESTRICTION; RING_NEG; RING_ADD; RING_MUL; RING_0] THEN
  X_GEN_TAC `x:K->A` THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{i | i IN k /\ ~((x:K->A) i = ring_0 r)}` THEN
    ASM_SIMP_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let FREE_MODULE_MAP_IN_CARRIER = prove
 (`!r s (h:A->B) (k:K->bool) x.
        ring_homomorphism(r,s) h /\
        x IN group_carrier(FST(free_module r k))
        ==> free_module_map k h x IN group_carrier(FST(free_module s k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `k:K->bool` o
    MATCH_MP MODULE_HOMOMORPHISM_FREE_MODULE_MAP) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let FREE_MODULE_MAP_ID = prove
 (`!(r:A ring) (k:K->bool) x.
        x IN group_carrier(FST(free_module r k))
        ==> free_module_map k (\a. a) x = x /\ free_module_map k I x = x`,
  REWRITE_TAC[CONJUNCT1 FREE_MODULE; IN_ELIM_THM; free_module_map] THEN
  REWRITE_TAC[I_O_ID; RESTRICTION_FIXPOINT; IN] THEN
  REWRITE_TAC[o_DEF; ETA_AX] THEN SIMP_TAC[RESTRICTION_FIXPOINT; IN]);;

let FREE_MODULE_MAP_COMPOSE = prove
 (`!(k:K->bool) (h:A->B) (g:B->C) x.
        free_module_map k (g o h) x =
        free_module_map k g (free_module_map k h x)`,
  REWRITE_TAC[free_module_map; FUN_EQ_THM; RESTRICTION; o_THM] THEN
  MESON_TAC[]);;

let FREE_MODULE_MAP_BASIS = prove
 (`!r s (h:A->B) (k:K->bool) i.
        ring_homomorphism(r,s) h
        ==> free_module_map k h (free_module_basis r k i) =
            free_module_basis s k i`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[free_module_map; free_module_basis; FUN_EQ_THM; RESTRICTION;
              o_THM] THEN
  X_GEN_TAC `j:K` THEN ASM_CASES_TAC `(j:K) IN k` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]);;

(* ------------------------------------------------------------------------- *)
(* Bases through a tower. If c is a finite basis of s over r (through h) and *)
(* b a finite basis of the module M over s, the products x y for x in c and  *)
(* y in b form a basis of restrict_scalars h M over r, and (x,y) |-> x y is  *)
(* injective on c x b. So a finite free module over a finite free algebra is *)
(* finite free over the base ring.                                           *)
(* ------------------------------------------------------------------------- *)

(* The independence of the products x y: a double sum of d x y times x y,    *)
(* with the d x y in r, is zero only if all the d x y are.                   *)
let RESTRICT_SCALARS_BASIS_COEFFICIENTS = prove
 (`!r s (h:A->C) G (e:C->B->B) c b d.
        ring_homomorphism(r,s) h /\ module s (G,e) /\
        module_basis r (algebra_module (r,s) h) c /\ FINITE c /\
        module_basis s (G,e) b /\ FINITE b /\
        (!x y. x IN c /\ y IN b ==> d x y IN ring_carrier r) /\
        group_sum G b (\y. group_sum G c (\x. e (h (d x y)) (e x y))) =
        group_id G
        ==> !x y. x IN c /\ y IN b ==> d x y = ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_module]) THEN
  SUBGOAL_THEN `(c:C->bool) SUBSET ring_carrier s /\
                (b:B->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[module_basis; MODULE_INDEPENDENT_IMP_SUBSET;
                  RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  SUBGOAL_THEN
   `!x y. (x:C) IN c /\ (y:B) IN b ==> (h:A->C) (d x y) IN ring_carrier s`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN b
        ==> group_sum G c (\x. (e:C->B->B) ((h:A->C) (d x y)) (e x y)) =
            e (ring_sum s c (\x. ring_mul s (h (d x y)) x)) y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) MODULE_RING_SUM_SMUL o
      rand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(h:A->C) (d (x:C) (y:B)) IN ring_carrier s /\ x IN ring_carrier s /\
      y IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; MODULE_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. (y:B) IN b
        ==> ring_sum s c (\x:C. ring_mul s ((h:A->C) ((d:C->B->A) x y)) x) =
            ring_0 s`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL
     [`b:B->bool`;
      `\y:B. ring_sum (s:C ring) c
               (\x:C. ring_mul s ((h:A->C) ((d:C->B->A) x y)) x)`] o
     CONJUNCT2 o CONJUNCT1 o REWRITE_RULE[module_basis; module_independent] o
     check (fun th -> rand(concl th) = `b:B->bool`)) THEN
    REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_SUM] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:C`; `y:B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`c:C->bool`; `\x:C. (d:C->B->A) x y`] o
    CONJUNCT2 o CONJUNCT1 o REWRITE_RULE[module_basis; module_independent] o
    check (fun th -> rand(concl th) = `c:C->bool`)) THEN
  REWRITE_TAC[SUBSET_REFL] THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP]);;

let MODULE_BASIS_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) c b.
        ring_homomorphism(r,s) h /\ module s M /\
        module_basis r (algebra_module (r,s) h) c /\ FINITE c /\
        module_basis s M b /\ FINITE b
        ==> module_basis r (restrict_scalars h M)
             {SND M x y | x IN c /\ y IN b} /\
            (!x y x' y'. x IN c /\ y IN b /\ x' IN c /\ y' IN b /\
                         SND M x y = SND M x' y'
                         ==> x = x' /\ y = y')`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`;
                       `e:C->B->B`; `c:C->bool`; `b:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(c:C->bool) SUBSET ring_carrier s /\
                (b:B->bool) SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_module]) THEN
    ASM_SMT_TAC[module_basis; MODULE_INDEPENDENT_IMP_SUBSET;
                  RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN c /\ y IN b ==> (e:C->B->B) x y IN group_carrier G`
  ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RESTRICT_SCALARS_PAIR; module_basis; module_independent];
    ALL_TAC] THENL
   [CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`;
                     `(G:B group,e:C->B->B)`; `c:C->bool`; `b:B->bool`]
        MODULE_SPAN_RESTRICT_SCALARS_PRODUCT) THEN
      REWRITE_TAC[FST; SND; RESTRICT_SCALARS_PAIR] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[module_basis; algebra_module;
                                  RING_ADDITIVE_GROUP]) THEN
      ASM_REWRITE_TAC[algebra_module]] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`t:B->bool`; `d:B->A`] THEN
    REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`X:B->C`; `Y:B->B`] THEN DISCH_TAC THEN
    DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`;
      `e:C->B->B`; `c:C->bool`; `b:B->bool`;
      `\x y. if (y,x) IN IMAGE (\z. (Y:B->B) z,(X:B->C) z) t
             then (d:B->A) (e x y) else ring_0 r`]
      RESTRICT_SCALARS_BASIS_COEFFICIENTS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        UNDISCH_TAC `(y:B,x:C) IN IMAGE (\z. (Y:B->B) z,(X:B->C) z) t` THEN
        REWRITE_TAC[IN_IMAGE; PAIR_EQ] THEN ASM_SMT_TAC[];
        ALL_TAC];
      DISCH_TAC THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`(X:B->C) z`; `(Y:B->B) z`]) THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `((Y:B->B) z,(X:B->C) z) IN IMAGE (\z. Y z,X z) t`
        (fun th -> REWRITE_TAC[th]) THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[]] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
    MP_TAC(ISPECL [`G:B group`; `b:B->bool`; `\y:B. (c:C->bool)`;
      `\y x. (e:C->B->B) ((h:A->C)
         (if (y,x) IN IMAGE (\z. (Y:B->B) z,(X:B->C) z) t
          then (d:B->A) (e x y) else ring_0 r)) (e x y)`]
      ABELIAN_GROUP_SUM_SUM_PRODUCT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`y:B`; `x:C`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(MATCH_MP MODULE_SMUL
        (ASSUME `module (s:C ring) (G:B group,e:C->B->B)`)) THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(y:B,x:C) IN IMAGE (\z. (Y:B->B) z,(X:B->C) z) t` THEN
      REWRITE_TAC[IN_IMAGE; PAIR_EQ] THEN ASM_SMT_TAC[];
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum G (IMAGE (\z. (Y:B->B) z,(X:B->C) z) t)
       (\(i,j). (e:C->B->B) ((h:A->C)
          (if (i,j) IN IMAGE (\z. Y z,X z) t then (d:B->A) (e j i)
           else ring_0 r)) (e j i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
        REWRITE_TAC[FORALL_PAIR_THM] THEN
        MAP_EVERY X_GEN_TAC [`i:B`; `j:C`] THEN
        REWRITE_TAC[IN_ELIM_PAIR_THM] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(fun th ->
          REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
        MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL
          (ASSUME `module (s:C ring) (G:B group,e:C->B->B)`)) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o check
      (fun th -> rand(concl th) = `group_id(G:B group)` &&
                 can (find_term ((=) `t:B->bool`)) (concl th))) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `((Y:B->B) z,(X:B->C) z) IN IMAGE (\z. Y z,X z) t`
      (fun th -> REWRITE_TAC[th]) THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:C`; `y:B`; `x':C`; `y':B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:C) IN ring_carrier s /\ (x':C) IN ring_carrier s /\
                (y:B) IN group_carrier G /\ (y':B) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `trivial_ring(s:C ring)` THENL
   [SUBGOAL_THEN `!z:B. z IN group_carrier G ==> z = group_id G` MP_TAC THENL
     [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `(e:C->B->B) (ring_1 s) z` THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(MATCH_MP MODULE_1_SMUL
          (ASSUME `module (s:C ring) (G:B group,e:C->B->B)`)) THEN
        ASM_REWRITE_TAC[];
        RULE_ASSUM_TAC(REWRITE_RULE[TRIVIAL_RING_10]) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL
          (ASSUME `module (s:C ring) (G:B group,e:C->B->B)`)) THEN
        ASM_REWRITE_TAC[]];
      RULE_ASSUM_TAC(REWRITE_RULE[trivial_ring]) THEN
      ASM_SMT_TAC[IN_SING]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~trivial_ring(r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_FROM_TRIVIAL_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) = y'` SUBST_ALL_TAC THENL
   [ASM_CASES_TAC `(y:B) = y'` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `x:C = ring_0 s` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL
       [`{y:B,y'}`; `\z:B. if z = y then (x:C) else ring_neg s x'`] o
       CONJUNCT2 o CONJUNCT1 o REWRITE_RULE[module_basis; module_independent] o
       check (fun th -> rand(concl th) = `b:B->bool`)) THEN
      ANTS_TAC THENL
       [ALL_TAC;
        DISCH_THEN(MP_TAC o SPEC `y:B`) THEN REWRITE_TAC[IN_INSERT]] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[FINITE_INSERT; FINITE_SING];
        ASM SET_TAC[];
        REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_NEG];
        ALL_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT; FINITE_SING;
                   GROUP_SUM_SING; IN_SING] THEN
      MODULE_ASM_SIMP_TAC[RING_NEG; GROUP_MUL_RINV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:C ring) h`;
                   `c:C->bool`] MODULE_INDEPENDENT_NONZERO) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE;
                 RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [UNDISCH_TAC `module_basis r (algebra_module (r,s) (h:A->C)) c` THEN
      REWRITE_TAC[algebra_module; module_basis] THEN SIMP_TAC[];
      UNDISCH_TAC `(x:C) IN c` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`{y':B}`; `\z:B. ring_sub s (x:C) x'`] o
    CONJUNCT2 o CONJUNCT1 o REWRITE_RULE[module_basis; module_independent] o
    check (fun th -> rand(concl th) = `b:B->bool`)) THEN
  ASM_SIMP_TAC[FINITE_SING; SING_SUBSET; IN_SING; RING_SUB; GROUP_SUM_SING;
               RING_SUB_EQ_0] THEN
  ANTS_TAC THENL
   [MODULE_ASM_SIMP_TAC[GROUP_DIV_REFL; RING_SUB]; MESON_TAC[]]);;

let FINITE_FREE_MODULE_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)).
        ring_homomorphism(r,s) h /\ module s M /\
        finite_free_module r (algebra_module (r,s) h) /\
        finite_free_module s M
        ==> finite_free_module r (restrict_scalars h M)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_free_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:C->bool` STRIP_ASSUME_TAC)
                     (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `{SND (M:B group#(C->B->B)) x y | (x:C) IN c /\ (y:B) IN b}` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`SND(M:B group#(C->B->B))`; `c:C->bool`;
                   `\x:C. (b:B->bool)`] FINITE_PRODUCT_DEPENDENT) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `M:B group#(C->B->B)`;
                   `c:C->bool`; `b:B->bool`]
      MODULE_BASIS_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

(* ------------------------------------------------------------------------- *)
(* A module killed by an ideal j as a module over r/j. quotient_ring_action  *)
(* e lets a coset act through one of its elements, picked by the choice      *)
(* operator; on a module that j kills this is the action of every element of *)
(* the coset, and makes it a module over r/j. Homomorphisms and isomorphisms *)
(* over r stay so over r/j.                                                  *)
(* ------------------------------------------------------------------------- *)

let quotient_ring_action = new_definition
 `quotient_ring_action (e:A->B->B) = \(c:A->bool) x. e (@a. a IN c) x`;;

let QUOTIENT_RING_ACTION_RING_COSET = prove
 (`!r j G (e:A->B->B) a x.
        ring_ideal r j /\ module r (G,e) /\
        a IN ring_carrier r /\ x IN group_carrier G /\
        (!b. b IN j ==> e b x = group_id G)
        ==> quotient_ring_action e (ring_coset r j a) x = e a x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[quotient_ring_action] THEN
  SUBGOAL_THEN
   `?h:A. h IN j /\ (@b. b IN ring_coset r j a) = ring_add r a h`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\b:A. b IN ring_coset r j a`; `a:A`] SELECT_AX) THEN
    REWRITE_TAC[ring_coset; IN_ELIM_THM] THEN ANTS_TAC THENL
     [EXISTS_TAC `ring_0 r:A` THEN
      ASM_SIMP_TAC[RING_ADD_RZERO; IN_RING_IDEAL_0];
      MESON_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(h:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MODULE_ASM_SIMP_TAC[GROUP_MUL_RID]);;

let MODULE_QUOTIENT_RING_ACTION = prove
 (`!r j G (e:A->B->B).
        ring_ideal r j /\ module r (G,e) /\
        (!a x. a IN j /\ x IN group_carrier G ==> e a x = group_id G)
        ==> module (quotient_ring r j) (G,quotient_ring_action e)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier r /\ x IN group_carrier G
          ==> quotient_ring_action (e:A->B->B) (ring_coset r j a) x = e a x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QUOTIENT_RING_ACTION_RING_COSET THEN
    EXISTS_TAC `G:B group` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[module_def] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; QUOTIENT_RING_1; RING_1] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_ADD; QUOTIENT_RING_MUL; RING_ADD; RING_MUL;
               GROUP_MUL] THEN
  MODULE_ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_QUOTIENT_RING_ACTION = prove
 (`!r j G (e:A->B->B) H (f:A->C->C) h.
        ring_ideal r j /\ module_homomorphism r ((G,e),(H,f)) h
        ==> module_homomorphism (quotient_ring r j)
             ((G,quotient_ring_action e),(H,quotient_ring_action f)) h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_PAIR]) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_PAIR; quotient_ring_action] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IMP_CONJ; RIGHT_FORALL_IMP_THM;
               FORALL_IN_GSPEC] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\b:A. b IN ring_coset r j a`; `a:A`] SELECT_AX) THEN
  REWRITE_TAC[ring_coset; IN_ELIM_THM] THEN ANTS_TAC THENL
   [EXISTS_TAC `ring_0 r:A` THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; IN_RING_IDEAL_0];
    ASM_MESON_TAC[RING_ADD; RING_IDEAL_IMP_SUBSET; SUBSET]]);;

let MODULE_ISOMORPHISM_QUOTIENT_RING_ACTION = prove
 (`!r j G (e:A->B->B) H (f:A->C->C) h.
        ring_ideal r j /\ module_isomorphism r ((G,e),(H,f)) h
        ==> module_isomorphism (quotient_ring r j)
             ((G,quotient_ring_action e),(H,quotient_ring_action f)) h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[module_isomorphism; MODULE_ISOMORPHISMS_PAIR] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:C->B` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `g:C->B` THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_QUOTIENT_RING_ACTION]);;

let ISOMORPHIC_MODULE_QUOTIENT_RING_ACTION = prove
 (`!r j G (e:A->B->B) H (f:A->C->C).
        ring_ideal r j /\ isomorphic_module r ((G,e),(H,f))
        ==> isomorphic_module (quotient_ring r j)
             ((G,quotient_ring_action e),(H,quotient_ring_action f))`,
  REWRITE_TAC[isomorphic_module] THEN
  MESON_TAC[MODULE_ISOMORPHISM_QUOTIENT_RING_ACTION]);;

(* ------------------------------------------------------------------------- *)
(* M/jM as a module over r/j. module_mod_ideal r M j is M/jM with the action *)
(* quotient_ring_action of r/j. A set spans M modulo jM exactly when its     *)
(* image spans M/jM over r/j, and the images of a finite basis of M form a   *)
(* basis of M/jM over r/j, since the elements of jM have coordinates in j;   *)
(* for a proper ideal j the images of distinct elements of the basis are     *)
(* distinct.                                                                 *)
(* ------------------------------------------------------------------------- *)

let module_mod_ideal = new_definition
 `module_mod_ideal r (M:B group#(A->B->B)) j =
        quotient_group (FST M)
         (module_ideal_product r M j (group_carrier(FST M))),
        quotient_ring_action
         (\a c. group_setmul (FST M)
                  (module_ideal_product r M j (group_carrier(FST M)))
                  (IMAGE (SND M a) c))`;;

let MODULE_MODULE_MOD_IDEAL = prove
 (`!r (M:B group#(A->B->B)) j.
        module r M /\ ring_ideal r j
        ==> module (quotient_ring r j) (module_mod_ideal r M j)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; module_mod_ideal] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `n = module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)` THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `quotient_group G (n:B->bool)`;
                 `\a c. group_setmul G n (IMAGE ((e:A->B->B) a) c)`]
         MODULE_QUOTIENT_RING_ACTION) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `n:B->bool`]
      MODULE_QUOTIENT_MODULE) THEN
    ASM_REWRITE_TAC[quotient_module];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `c:B->bool`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    QUOTIENT_MODULE_SMUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `(e:A->B->B) a x`]
    RIGHT_COSET_EQ_SUBGROUP) THEN
  MODULE_ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[normal_subgroup_of]; DISCH_THEN SUBST1_TAC] THEN
  EXPAND_TAC "n" THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
  ASM_REWRITE_TAC[]);;

(* In M/jM the coset of b in r/j takes the coset of x to the coset of b x.   *)
let MODULE_MOD_IDEAL_ACTION = prove
 (`!r G (e:A->B->B) j b x.
        module r (G,e) /\ ring_ideal r j /\
        b IN ring_carrier r /\ x IN group_carrier G
        ==> SND(module_mod_ideal r (G,e) j) (ring_coset r j b)
             (right_coset G (module_ideal_product r (G,e) j (group_carrier G))
                          x) =
            right_coset G (module_ideal_product r (G,e) j (group_carrier G))
                        (e b x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[module_mod_ideal; FST; SND] THEN
  ABBREV_TAC
   `n = module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)` THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
    QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `quotient_group G (n:B->bool)`;
                 `\a c. group_setmul G n (IMAGE ((e:A->B->B) a) c)`;
                 `b:A`; `right_coset G n (x:B)`]
    QUOTIENT_RING_ACTION_RING_COSET) THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `n:B->bool`]
        MODULE_QUOTIENT_MODULE) THEN
      ASM_REWRITE_TAC[quotient_module];
      ALL_TAC] THEN
    CONJ_TAC THENL [EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `(e:A->B->B) c x`]
      RIGHT_COSET_EQ_SUBGROUP) THEN
    MODULE_ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[normal_subgroup_of]; DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "n" THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

let MODULE_MOD_IDEAL_SPAN = prove
 (`!r G (e:A->B->B) j s.
        module r (G,e) /\ ring_ideal r j /\ s SUBSET group_carrier G
        ==> (module_span (quotient_ring r j) (module_mod_ideal r (G,e) j)
              (IMAGE (right_coset G
                       (module_ideal_product r (G,e) j (group_carrier G))) s) =
             group_carrier(FST(module_mod_ideal r (G,e) j)) <=>
             group_setmul G (module_span r (G,e) s)
               (module_ideal_product r (G,e) j (group_carrier G)) =
             group_carrier G)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `j:A->bool`]
    MODULE_MODULE_MOD_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`]
    MODULE_MOD_IDEAL_ACTION) THEN
  ASM_REWRITE_TAC[module_mod_ideal; FST; SND] THEN
  ABBREV_TAC
   `n = module_ideal_product r (G,(e:A->B->B)) j (group_carrier G)` THEN
  ABBREV_TAC
   `E = quotient_ring_action
         (\a c. group_setmul G n (IMAGE ((e:A->B->B) a) c))` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    MODULE_IMP_ABELIAN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G /\ n subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN group_carrier G
          ==> right_coset G n x IN group_carrier(quotient_group G n)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (G,quotient_group G n) (right_coset G (n:B->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. submodule (quotient_ring r j)
          (quotient_group G (n:B->bool),
           (E:(A->bool)->(B->bool)->(B->bool))) t <=>
        t subgroup_of quotient_group G n /\
        !b u. b IN ring_carrier r /\ u IN t
              ==> E (ring_coset r j b) u IN t`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[submodule; QUOTIENT_RING_CARRIER] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP] THEN EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_IMP_SUBSET THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN
      ASM_SIMP_TAC[SUBMODULE_GROUP_SETMUL; SUBMODULE_MODULE_SPAN];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `right_coset G n (x:B) IN
      IMAGE (right_coset G n) (module_span r (G,(e:A->B->B)) s)`
    MP_TAC THENL
     [MP_TAC(ISPECL [`quotient_ring r (j:A->bool)`;
        `quotient_group G (n:B->bool)`;
        `E:(A->bool)->(B->bool)->(B->bool)`;
        `IMAGE (right_coset G (n:B->bool)) s`;
        `IMAGE (right_coset G (n:B->bool))
               (module_span r (G,(e:A->B->B)) s)`] MODULE_SPAN_MINIMAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [CONJ_TAC THENL
           [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
            EXISTS_TAC `G:B group` THEN
            ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_MODULE_SPAN];
            REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
            X_GEN_TAC `b:A` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN
            DISCH_TAC THEN
            SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
             [ASM_SMT_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
            ASM_SIMP_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
            ASM_SMT_TAC[SUBMODULE_MODULE_SPAN; submodule]];
          MATCH_MP_TAC(SET_RULE
           `(t:B->bool) SUBSET u
            ==> ((k:(B->bool)->bool) INTER IMAGE (f:B->B->bool) t) SUBSET
                IMAGE f u`) THEN
          MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM_REWRITE_TAC[]];
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
        EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `x:B`; `y:B`]
        RIGHT_COSET_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`y:B`; `group_div G x (y:B)`] THEN
      ASM_REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS `group_mul G (group_div G x y) (y:B)` THEN
      CONJ_TAC THENL
       [W(fun (asl,w) -> let th = GROUP_RULE w in
          MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_SIMP_TAC[]));
        UNDISCH_TAC `abelian_group (G:B group)` THEN
        REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_DIV]]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`quotient_ring r (j:A->bool)`;
                   `quotient_group G (n:B->bool)`;
                   `E:(A->bool)->(B->bool)->(B->bool)`;
                   `IMAGE (right_coset G (n:B->bool)) s`]
      MODULE_SPAN_SUBSET) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC
   `W = module_span (quotient_ring r j)
         (quotient_group G n,(E:(A->bool)->(B->bool)->(B->bool)))
         (IMAGE (right_coset G (n:B->bool)) s)` THEN
  SUBGOAL_THEN
   `submodule (quotient_ring r j)
      (quotient_group G n,(E:(A->bool)->(B->bool)->(B->bool))) W`
  MP_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `submodule r (G,(e:A->B->B))
      {y | y IN group_carrier G /\ right_coset G (n:B->bool) y IN W}`
  ASSUME_TAC THENL
   [REWRITE_TAC[submodule] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `quotient_group G (n:B->bool)` THEN
      ASM_REWRITE_TAC[ETA_AX];
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`b:A`; `x:B`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `right_coset G n ((e:A->B->B) b x) =
        (E:(A->bool)->(B->bool)->(B->bool)) (ring_coset r j b)
          (right_coset G n x)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G,(e:A->B->B)) s SUBSET
    {y | y IN group_carrier G /\ right_coset G (n:B->bool) y IN W} /\
    n SUBSET
    {y | y IN group_carrier G /\ right_coset G (n:B->bool) y IN W}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INTER] THEN
      X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "W" THEN
      MP_TAC(ISPECL [`quotient_ring r (j:A->bool)`;
        `quotient_group G (n:B->bool)`;
        `E:(A->bool)->(B->bool)->(B->bool)`;
        `IMAGE (right_coset G (n:B->bool)) s`] MODULE_SPAN_SUPERSET) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[SUBSET];
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[subgroup_of; SUBSET]; ASM_REWRITE_TAC[]] THEN
      MP_TAC(ISPECL [`G:B group`; `n:B->bool`; `y:B`]
        RIGHT_COSET_EQ_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `group_id(quotient_group G n) = (n:B->bool)`
       (SUBST1_TAC o SYM) THENL [ASM_SIMP_TAC[QUOTIENT_GROUP]; ALL_TAC] THEN
      ASM_SMT_TAC[subgroup_of]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul G (module_span r (G,(e:A->B->B)) s) n SUBSET
    {y | y IN group_carrier G /\ right_coset G (n:B->bool) y IN W}`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o check
     (fun th -> can (find_term ((=) `W:(B->bool)->bool`)) (concl th) &&
                name_of(fst(strip_comb(concl th))) = "submodule")) THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
    REWRITE_TAC[group_setmul; SUBSET; FORALL_IN_GSPEC] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM SET_TAC[];
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_IN_GSPEC] THEN SIMP_TAC[]]);;

(* A linear combination of elements of a finite basis lies in jM only if its *)
(* coefficients are in j.                                                    *)
let MODULE_IDEAL_PRODUCT_BASIS_COEFFICIENTS = prove
 (`!r (M:B group#(A->B->B)) j b t a.
        module r M /\ ring_ideal r j /\ module_basis r M b /\ FINITE b /\
        t SUBSET b /\ (!x. x IN t ==> a x IN ring_carrier r) /\
        group_sum (FST M) t (\x. SND M (a x) x) IN
        module_ideal_product r M j (group_carrier(FST M))
        ==> !x. x IN t ==> a x IN j`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                       `b:B->bool`; `t:B->bool`; `a:B->A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  ABBREV_TAC `ph = \c:B->A. group_sum G b (\x. (e:A->B->B) (c x) x)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (b:B->bool)`;
                 `(G:B group,e:A->B->B)`; `ph:(B->A)->B`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:B->B->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module_ideal_product r (G,e) j (group_carrier G) SUBSET
    {y | y IN group_carrier G /\
         (ps:B->B->A) y IN {c | c IN group_carrier(FST(free_module r b)) /\
                                !i. i IN b ==> c i IN j}}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
               `FST(free_module (r:A ring) (b:B->bool))`;
               `SND(free_module (r:A ring) (b:B->bool))`; `ps:B->B->A`;
               `{c | c IN group_carrier(FST(free_module r b)) /\
                     !i. i IN b ==> (c:B->A) i IN j}`]
        SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
      REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE; SUBMODULE_FREE_MODULE_COORDINATES] THEN
      ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:A`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[module_homomorphism; FST;
      SND; group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
      MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_SMUL];
      MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (b:B->bool)`]
        MODULE_SMUL_GEN) THEN
      REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[FREE_MODULE] THEN SIMP_TAC[RESTRICTION] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_SMT_TAC[FREE_MODULE_COORDINATE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[module_basis; MODULE_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `c0 = RESTRICTION b (\x:B. if x IN t then (a:B->A) x else ring_0 r)` THEN
  SUBGOAL_THEN `(c0:B->A) IN group_carrier(FST(free_module r b))`
  ASSUME_TAC THENL
   [EXPAND_TAC "c0" THEN MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ph:(B->A)->B) c0 = group_sum G t (\x. (e:A->B->B) (a x) x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ph" THEN
    TRANS_TAC EQ_TRANS
     `group_sum G b
       (\x. (e:A->B->B) (if x IN t then a x else ring_0 r) x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN EXPAND_TAC "c0" THEN
      SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum G t
       (\x. (e:A->B->B) (if x IN t then a x else ring_0 r) x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[MODULE_0_SMUL; SUBSET];
      MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  UNDISCH_TAC
   `module_ideal_product r (G,e) j (group_carrier G) SUBSET
    {y | y IN group_carrier G /\
         (ps:B->B->A) y IN
         {c | c IN group_carrier (FST (free_module r b)) /\
              (!i. i IN b ==> c i IN j)}}` THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `(ph:(B->A)->B) c0`) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B` o CONJUNCT2) THEN EXPAND_TAC "c0" THEN
  SUBGOAL_THEN `(x:B) IN b` ASSUME_TAC THENL
   [ASM SET_TAC[]; ASM_SIMP_TAC[RESTRICTION]]);;

let MODULE_BASIS_MOD_IDEAL = prove
 (`!r (M:B group#(A->B->B)) j b.
        module r M /\ ring_ideal r j /\ module_basis r M b /\ FINITE b
        ==> module_basis (quotient_ring r j) (module_mod_ideal r M j)
             (IMAGE (right_coset (FST M)
                      (module_ideal_product r M j (group_carrier(FST M))))
                    b) /\
            (proper_ideal r j
             ==> !x y. x IN b /\ y IN b /\
                       right_coset (FST M)
                        (module_ideal_product r M j (group_carrier(FST M))) x =
                       right_coset (FST M)
                        (module_ideal_product r M j (group_carrier(FST M))) y
                       ==> x = y)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                       `b:B->bool`] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `n = module_ideal_product r (G,e:A->B->B) j (group_carrier G)` THEN
  SUBGOAL_THEN `submodule r (G,e:A->B->B) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `(n:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[module_basis; MODULE_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `FST(module_mod_ideal r (G,e:A->B->B) j) = quotient_group G n`
  ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[module_mod_ideal]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[PROPER_IDEAL] THEN STRIP_TAC] THENL
   [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
    REWRITE_TAC[module_basis; module_independent] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
    REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
     [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC];
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                     `b:B->bool`] MODULE_MOD_IDEAL_SPAN) THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[module_basis]) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[group_setmul] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[GROUP_MUL; subgroup_of; SUBSET];
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        MAP_EVERY EXISTS_TAC [`x:B`; `group_id G:B`] THEN
        ASM_SMT_TAC[GROUP_MUL_RID; subgroup_of]]] THEN
    MAP_EVERY X_GEN_TAC [`t:(B->bool)->bool`; `c:(B->bool)->(A->bool)`] THEN
    REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `X:(B->bool)->B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `a:(B->bool)->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!z. z IN t
          ==> SND (module_mod_ideal r (G,e) j) ((c:(B->bool)->(A->bool)) z) z =
              right_coset G n ((e:A->B->B) (a z) ((X:(B->bool)->B) z))`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(a:(B->bool)->A) z IN ring_carrier r /\
        (c:(B->bool)->(A->bool)) z = ring_coset r j (a z) /\
        z = right_coset G n ((X:(B->bool)->B) z) /\ X z IN b`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
      FIRST_ASSUM(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`;
                     `(a:(B->bool)->A) z`; `(X:(B->bool)->B) z`]
        MODULE_MOD_IDEAL_ACTION) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum (quotient_group G n) t
       (\x. SND (module_mod_ideal r (G,e) j)
                ((c:(B->bool)->(A->bool)) x) x) =
      right_coset G n
       (group_sum G t (\z. (e:A->B->B) (a z) ((X:(B->bool)->B) z)))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `group_sum (quotient_group G n) t
         (\z. right_coset G n ((e:A->B->B) (a z) ((X:(B->bool)->B) z)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`G:B group`; `quotient_group G (n:B->bool)`;
                     `right_coset G (n:B->bool)`; `t:(B->bool)->bool`;
                     `\z. (e:A->B->B) (a z) ((X:(B->bool)->B) z)`]
        GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[ABELIAN_QUOTIENT_GROUP; GROUP_HOMOMORPHISM_RIGHT_COSET;
                   FINITE_RESTRICT; o_DEF] THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SMT_TAC[MODULE_SMUL; SUBSET];
        DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; GROUP_SUM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_sum G t (\z. (e:A->B->B) (a z) ((X:(B->bool)->B) z)) =
      group_sum G (IMAGE X t)
       (\x. e ((a:(B->bool)->A) (right_coset G n x)) x)`
    ASSUME_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o rand o snd) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[o_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`;
      `b:B->bool`; `IMAGE (X:(B->bool)->B) t`;
      `\x. (a:(B->bool)->A) (right_coset G n x)`]
      MODULE_IDEAL_PRODUCT_BASIS_COEFFICIENTS) THEN
    ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    X_GEN_TAC `z:B->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `(a:(B->bool)->A) z`]
      RING_COSET_EQ_IDEAL) THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `x:B = y` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G /\ (y:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_div G x (y:B) IN n` ASSUME_TAC THENL
     [ASM_MESON_TAC[RIGHT_COSET_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum G {x,y}
       (\z. (e:A->B->B) (if z = x then ring_1 r else ring_neg r (ring_1 r))
                        z) =
      group_div G x y`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT; FINITE_SING;
                   GROUP_SUM_SING; IN_SING] THEN
      MODULE_ASM_SIMP_TAC[RING_1; RING_NEG; group_div];
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[FST; SND] (ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
      `j:A->bool`; `b:B->bool`; `{x:B,y}`;
      `\z:B. if z = x then ring_1 r else ring_neg r (ring_1 r:A)`]
      MODULE_IDEAL_PRODUCT_BASIS_COEFFICIENTS)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN SIMP_TAC[RING_1; RING_NEG];
      DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[IN_INSERT]]]);;

let FINITE_FREE_MODULE_MOD_IDEAL = prove
 (`!r (M:B group#(A->B->B)) j.
        module r M /\ ring_ideal r j /\ finite_free_module r M
        ==> finite_free_module (quotient_ring r j) (module_mod_ideal r M j)`,
  REWRITE_TAC[finite_free_module] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `IMAGE (right_coset (FST(M:B group#(A->B->B)))
            (module_ideal_product (r:A ring) M j (group_carrier(FST M))))
          (b:B->bool)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `j:A->bool`; `b:B->bool`]
    MODULE_BASIS_MOD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;
