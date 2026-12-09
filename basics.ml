(* ========================================================================= *)
(* More syntax constructors, and prelogical utilities like matching.         *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(*     (c) Copyright, Andrea Gabrielli, Marco Maggesi 2017-2018              *)
(* ========================================================================= *)

needs "fusion.ml";;

(* ------------------------------------------------------------------------- *)
(* Create probably-fresh variable                                            *)
(* ------------------------------------------------------------------------- *)

let genvar =
  let gcounter = ref 1 in
  fun ty -> let count = !gcounter in
             (gcounter := count + 1;
              mk_var("_"^(string_of_int count),ty));;

(* ------------------------------------------------------------------------- *)
(* Repeatable alternatives to genvar, whose results depend only on their     *)
(* arguments. The variable mk_genvar(n,ty) is named "_v" followed by the     *)
(* number n, a form of name that genvar never gives. "genvar_index tms" is   *)
(* the least n >= 1 such that no variable named in that way with a number    *)
(* >= n occurs, free or bound, in any of the terms tms. "genvars tms tys"    *)
(* gives a variable for each type in tys, numbered n, n + 1, ... in order    *)
(* where n is that index, so they are distinct from each other, from all     *)
(* the variables, free or bound, in tms, whatever their types, and from all  *)
(* those made by genvar. "genvar_index_goal (asl,w)" is the genvar_index of  *)
(* the terms of a goal: its conclusion w and the conclusions and hypotheses  *)
(* of its assumptions asl.                                                   *)
(* ------------------------------------------------------------------------- *)

let mk_genvar(n,ty) = mk_var("_v"^(string_of_int n),ty);;

let genvar_index =
  let rec number s i l acc =
    if i = l then acc else
    let d = Char.code(String.get s i) - 48 in
    if d < 0 || d > 9 || acc > (max_int - d) / 10 then -1
    else number s (i + 1) l (10 * acc + d) in
  let index s =
    let l = String.length s in
    if l < 3 || String.get s 0 <> '_' || String.get s 1 <> 'v' then -1
    else if String.get s 2 = '0' then (if l = 3 then 0 else -1)
    else number s 2 l 0 in
  let rec scan k tm =
    match tm with
      Var(s,_) -> let i = index s in
                  if i < k then k else if i < max_int then i + 1
                  else failwith "genvar_index: overflow"
    | Const(_,_) -> k
    | Comb(l,r) -> scan (scan k l) r
    | Abs(v,bod) -> scan (scan k v) bod in
  fun tms -> itlist (fun tm k -> scan k tm) tms 1;;

let genvars tms tys =
  let rec gvs n tys =
    match tys with
      [] -> []
    | ty::otys -> mk_genvar(n,ty)::gvs (n + 1) otys in
  if tys = [] then [] else gvs (genvar_index tms) tys;;

let genvar_index_goal (asl,w) =
  itlist (fun (_,th) n -> max n (genvar_index(concl th::hyp th)))
         asl (genvar_index [w]);;

(* ------------------------------------------------------------------------- *)
(* Convenient functions for manipulating types.                              *)
(* ------------------------------------------------------------------------- *)

let dest_fun_ty ty =
  match ty with
    Tyapp("fun",[ty1;ty2]) -> (ty1,ty2)
  | _ -> failwith "dest_fun_ty";;

let rec occurs_in ty bigty =
  bigty = ty ||
  is_type bigty && exists (occurs_in ty) (snd(dest_type bigty));;

let rec tysubst alist ty =
  try rev_assoc ty alist with Failure _ ->
  if is_vartype ty then ty else
  let tycon,tyvars = dest_type ty in
  mk_type(tycon,map (tysubst alist) tyvars);;

(* ------------------------------------------------------------------------- *)
(* A bit more syntax.                                                        *)
(* ------------------------------------------------------------------------- *)

let bndvar tm =
  try fst(dest_abs tm)
  with Failure _ -> failwith "bndvar: Not an abstraction";;

let body tm =
  try snd(dest_abs tm)
  with Failure _ -> failwith "body: Not an abstraction";;

let list_mk_comb(h,t) = rev_itlist (C (curry mk_comb)) t h;;

let list_mk_abs(vs,bod) = itlist (curry mk_abs) vs bod;;

let strip_comb = rev_splitlist dest_comb;;

let strip_abs = splitlist dest_abs;;

(* ------------------------------------------------------------------------- *)
(* Generic syntax to deal with some binary operators.                        *)
(*                                                                           *)
(* Note that "mk_binary" only works for monomorphic functions.               *)
(* ------------------------------------------------------------------------- *)

let is_binary s tm =
  match tm with
    Comb(Comb(Const(s',_),_),_) -> s' = s
  | _ -> false;;

let dest_binary s tm =
  match tm with
    Comb(Comb(Const(s',_),l),r) when s' = s -> (l,r)
  | _ -> failwith "dest_binary";;

let mk_binary s =
  let c = mk_const(s,[]) in
  fun (l,r) -> try mk_comb(mk_comb(c,l),r)
               with Failure _ -> failwith "mk_binary";;

(* ------------------------------------------------------------------------- *)
(* Produces a sequence of variants, considering previous inventions.         *)
(* ------------------------------------------------------------------------- *)

let rec variants av vs =
  if vs = [] then [] else
  let vh = variant av (hd vs) in vh::(variants (vh::av) (tl vs));;

(* ------------------------------------------------------------------------- *)
(* Gets all variables (free and/or bound) in a term, most recently found     *)
(* first. Those found so far are also kept in a finite function, so that     *)
(* the membership test is not linear.                                        *)
(* ------------------------------------------------------------------------- *)

let variables =
  let rec vars (acc,seen as a) tm =
    match tm with
      Var(_,_) -> if tryapplyd seen tm false then a
                  else tm::acc,(tm |-> true) seen
    | Const(_,_) -> a
    | Abs(v,bod) -> vars (if tryapplyd seen v false then a
                          else v::acc,(v |-> true) seen) bod
    | Comb(l,r) -> vars (vars a l) r in
  fun tm -> fst(vars ([],undefined) tm);;

(* ------------------------------------------------------------------------- *)
(* General substitution (for any free expression).                           *)
(* ------------------------------------------------------------------------- *)

let subst =
  let rec ssubst ilist tm =
    if ilist = [] then tm else
    try fst (find ((aconv tm) o snd) ilist) with Failure _ ->
    match tm with
      Comb(f,x) -> let f' = ssubst ilist f and x' = ssubst ilist x in
                   if f' == f && x' == x then tm else mk_comb(f',x')
    | Abs(v,bod) ->
          let ilist' = filter (not o (vfree_in v) o snd) ilist in
          mk_abs(v,ssubst ilist' bod)
    | _ -> tm in
  fun ilist ->
    let theta = filter (fun (s,t) -> compare s t <> 0) ilist in
    if theta = [] then (fun tm -> tm) else
    let ts,xs = unzip theta in
    fun tm ->
      let gs = genvars [tm] (map type_of xs) in
      let tm' = ssubst (zip gs xs) tm in
      if tm' == tm then tm else vsubst (zip ts gs) tm';;

(* ------------------------------------------------------------------------- *)
(* Alpha conversion term operation.                                          *)
(* ------------------------------------------------------------------------- *)

let alpha v tm =
  let v0,bod = try dest_abs tm
               with Failure _ -> failwith "alpha: Not an abstraction"in
  if v = v0 then tm else
  if type_of v = type_of v0 && not (vfree_in v bod) then
    mk_abs(v,vsubst[v,v0]bod)
  else failwith "alpha: Invalid new variable";;

(* ------------------------------------------------------------------------- *)
(* Make alpha-equivalent abstractions identical. Each abstraction in the     *)
(* terms of the list is replaced by the first abstraction met (through the   *)
(* list, and from left to right in a term) that it is alpha-equivalent to,   *)
(* so each result is alpha-equivalent to its term, and any two subterms of   *)
(* the results that are alpha-equivalent are equal. Code that compares such  *)
(* subterms by equality or by the order of terms, or uses them as keys, then *)
(* treats those that differ only in the names of bound variables as the      *)
(* same. A term in which nothing is replaced is returned as it is.           *)
(* ------------------------------------------------------------------------- *)

module Alphakey = struct
  type t = term
  let compare = alphaorder
end;;

module Alpha_set = Set.Make(Alphakey);;

module Physical_term_table = struct
  module Table = Hashtbl.Make(struct
    type t = int * term
    let equal (n,x) (m,y) = n = m && x == y
    let hash = Hashtbl.hash
  end)

  (* Rank is zero on binder-free terms. Otherwise it counts the longest    *)
  (* path from the root to an abstraction, including that abstraction.    *)
  (* It distinguishes the nodes of deep chains even when the bounded OCaml *)
  (* hash sees the same prefix. Rank lookups use the current depth or a    *)
  (* recently seen depth as a hint. Both tables check physical identity.  *)

  let map_abstractions f =
    let ranks = Table.create 31 and values = Table.create 31 in
    let recent = Array.make 64 0 in
    let rec rank depth t =
      match t with Var _ | Const _ -> 0 | _ ->
      let slot = Hashtbl.hash t land 63 and k = depth,t in
      try Table.find ranks (recent.(slot),t) with Not_found ->
      try Table.find ranks k with Not_found ->
      let sub = rank (depth+1) in
      let n = match t with
          Comb(l,r) -> let left = sub l in let longest = max left (sub r) in
                       if longest = 0 then 0 else longest+1
        | Abs(_,b) -> 1 + sub b
        | _ -> 0 in
      Table.add ranks k n;
      recent.(slot) <- depth; n in
    let rec visit depth t =
      let n = rank depth t in
      if n = 0 then t else
      let k = n,t in
      try Table.find values k with Not_found ->
      let sub = visit (depth+1) in
      let u = match t with
          Comb(l,r) -> let l' = sub l in let r' = sub r in
                       if l' == l && r' == r then t else mk_comb(l',r')
        | Abs(v,b) -> f sub t v b
        | _ -> t in
      Table.add values k u; u in
    visit 0
end;;

let alpha_share tms =
  let reps = ref Alpha_set.empty in
  let share = Physical_term_table.map_abstractions (fun share tm v bod ->
    (* Even a replaced abstraction can contain the first occurrence of a   *)
    (* smaller abstraction elsewhere in the input.                         *)
    let bod' = share bod in
    let t = if bod' == bod then tm else mk_abs(v,bod') in
    try let rep = Alpha_set.find t (!reps) in
        if compare rep t = 0 then t else rep
    with Not_found -> reps := Alpha_set.add t (!reps); t) in
  map share tms;;

(* ------------------------------------------------------------------------- *)
(* Type matching.                                                            *)
(* ------------------------------------------------------------------------- *)

let rec type_match vty cty sofar =
  if is_vartype vty then
     try if rev_assoc vty sofar = cty then sofar else failwith "type_match"
     with Failure "find" -> (cty,vty)::sofar
  else
     let vop,vargs = dest_type vty and cop,cargs = dest_type cty in
     if vop = cop then itlist2 type_match vargs cargs sofar
     else failwith "type_match";;

(* ------------------------------------------------------------------------- *)
(* Conventional matching version of mk_const (but with a sanity test).       *)
(* ------------------------------------------------------------------------- *)

let mk_mconst(c,ty) =
  try let uty = get_const_type c in
      let mat = type_match uty ty [] in
      let con = mk_const(c,mat) in
      if type_of con = ty then con else fail()
  with Failure _ -> failwith "mk_const: generic type cannot be instantiated";;

(* ------------------------------------------------------------------------- *)
(* Like mk_comb, but instantiates type variables in rator if necessary.      *)
(* ------------------------------------------------------------------------- *)

let mk_icomb(tm1,tm2) =
  let "fun",[ty;_] = dest_type (type_of tm1) in
  let tyins = type_match ty (type_of tm2) [] in
  mk_comb(inst tyins tm1,tm2);;

(* ------------------------------------------------------------------------- *)
(* Instantiates types for constant c and iteratively makes combination.      *)
(* ------------------------------------------------------------------------- *)

let list_mk_icomb cname args =
  let atys,_ = nsplit dest_fun_ty args (get_const_type cname) in
  let tyin = itlist2 (fun g a -> type_match g (type_of a)) atys args [] in
  list_mk_comb(mk_const(cname,tyin),args);;

(* ------------------------------------------------------------------------- *)
(* Free variables in assumption list and conclusion of a theorem.            *)
(* ------------------------------------------------------------------------- *)

let thm_frees th =
  let asl,c = dest_thm th in
  itlist (union o frees) asl (frees c);;

(* ------------------------------------------------------------------------- *)
(* Is one term free in another?                                              *)
(* ------------------------------------------------------------------------- *)

let rec free_in tm1 tm2 =
  if aconv tm1 tm2 then true
  else if is_comb tm2 then
    let l,r = dest_comb tm2 in free_in tm1 l || free_in tm1 r
  else if is_abs tm2 then
    let bv,bod = dest_abs tm2 in
    not (vfree_in bv tm1) && free_in tm1 bod
  else false;;

(* ------------------------------------------------------------------------- *)
(* Searching for terms.                                                      *)
(* ------------------------------------------------------------------------- *)

let rec find_term p tm =
  if p tm then tm else
  if is_abs tm then find_term p (body tm) else
  if is_comb tm then
    let l,r = dest_comb tm in
    try find_term p l with Failure _ -> find_term p r
  else failwith "find_term";;

let find_terms =
  let rec accum tl p tm =
    let tl' = if p tm then insert tm tl else tl in
    if is_abs tm then
       accum tl' p (body tm)
    else if is_comb tm then
       accum (accum tl' p (rator tm)) p (rand tm)
    else tl' in
  accum [];;

(* ------------------------------------------------------------------------- *)
(* General syntax for binders.                                               *)
(*                                                                           *)
(* NB! The "mk_binder" function expects polytype "A", which is the domain.   *)
(* ------------------------------------------------------------------------- *)

let is_binder s tm =
  match tm with
    Comb(Const(s',_),Abs(_,_)) -> s' = s
  | _ -> false;;

let dest_binder s tm =
  match tm with
    Comb(Const(s',_),Abs(x,t)) when s' = s -> (x,t)
  | _ -> failwith "dest_binder";;

let mk_binder op =
  let c = mk_const(op,[]) in
  fun (v,tm) -> mk_comb(inst [type_of v,aty] c,mk_abs(v,tm));;

(* ------------------------------------------------------------------------- *)
(* Syntax for binary operators.                                              *)
(* ------------------------------------------------------------------------- *)

let is_binop op tm =
  match tm with
    Comb(Comb(op',_),_) -> op' = op
  | _ -> false;;

let dest_binop op tm =
  match tm with
    Comb(Comb(op',l),r) when op' = op -> (l,r)
  | _ -> failwith "dest_binop";;

let mk_binop op tm1 =
  let f = mk_comb(op,tm1) in
  fun tm2 -> mk_comb(f,tm2);;

let list_mk_binop op = end_itlist (mk_binop op);;

let binops op = striplist (dest_binop op);;

(* ------------------------------------------------------------------------- *)
(* Some common special cases                                                 *)
(* ------------------------------------------------------------------------- *)

let is_conj = is_binary "/\\";;
let dest_conj = dest_binary "/\\";;
let conjuncts = striplist dest_conj;;

let is_imp = is_binary "==>";;
let dest_imp = dest_binary "==>";;

let is_forall = is_binder "!";;
let dest_forall = dest_binder "!";;
let strip_forall = splitlist dest_forall;;

let is_exists = is_binder "?";;
let dest_exists = dest_binder "?";;
let strip_exists = splitlist dest_exists;;

let is_disj = is_binary "\\/";;
let dest_disj = dest_binary "\\/";;
let disjuncts = striplist dest_disj;;

let is_neg tm =
  try fst(dest_const(rator tm)) = "~"
  with Failure _ -> false;;

let dest_neg tm =
  try let n,p = dest_comb tm in
      if fst(dest_const n) = "~" then p else fail()
  with Failure _ -> failwith "dest_neg";;

let is_uexists = is_binder "?!";;
let dest_uexists = dest_binder "?!";;

let dest_cons = dest_binary "CONS";;
let is_cons = is_binary "CONS";;
let dest_list tm =
  try let tms,nil = splitlist dest_cons tm in
      if fst(dest_const nil) = "NIL" then tms else fail()
  with Failure _ -> failwith "dest_list";;
let is_list = can dest_list;;

(* ------------------------------------------------------------------------- *)
(* Syntax for numerals.                                                      *)
(* ------------------------------------------------------------------------- *)

let dest_numeral =
  let rec dest_num tm =
    if try fst(dest_const tm) = "_0" with Failure _ -> false then num_0 else
    let l,r = dest_comb tm in
    let n = num_2 */ dest_num r in
    let cn = fst(dest_const l) in
    if cn = "BIT0" then n
    else if cn = "BIT1" then n +/ num_1
    else fail() in
  fun tm -> try let l,r = dest_comb tm in
                if fst(dest_const l) = "NUMERAL" then dest_num r else fail()
            with Failure _ -> failwith "dest_numeral";;

(* ------------------------------------------------------------------------- *)
(* Syntax for generalized abstractions.                                      *)
(*                                                                           *)
(* These are here because they are used by the preterm->term translator;     *)
(* preterms regard generalized abstractions as an atomic notion. This is     *)
(* slightly unclean --- for example we need locally some operations on       *)
(* universal quantifiers --- but probably simplest. It has to go somewhere!  *)
(* The constants used by mk_gabs are looked up in the constant table only    *)
(* the first time, and then instantiated.                                    *)
(* ------------------------------------------------------------------------- *)

let dest_gabs =
  let dest_geq = dest_binary "GEQ" in
  fun tm ->
    try if is_abs tm then dest_abs tm else
        let l,r = dest_comb tm in
        if not (fst(dest_const l) = "GABS") then fail() else
        let ltm,rtm = dest_geq(snd(strip_forall(body r))) in
        rand ltm,rtm
    with Failure _ -> failwith "dest_gabs: Not a generalized abstraction";;

let is_gabs = can dest_gabs;;

let mk_gabs =
  let consts = ref None in
  let get_consts () =
    match !consts with
      Some c -> c
    | None -> let c = mk_const("!",[]),mk_const("GEQ",[]),
                      mk_const("GABS",[]) in
              (consts := Some c; c) in
  fun (tm1,tm2) ->
    if is_var tm1 then mk_abs(tm1,tm2) else
    let fa,geq,gabs = get_consts() in
    let mk_forall(v,t) = mk_comb(inst [type_of v,aty] fa,mk_abs(v,t)) in
    let mk_geq(t1,t2) = mk_comb(mk_comb(inst [type_of t1,aty] geq,t1),t2) in
    let fvs = frees tm1 in
    let fty = mk_fun_ty (type_of tm1) (type_of tm2) in
    let f = variant (frees tm1 @ frees tm2) (mk_var("f",fty)) in
    let bod = mk_abs(f,itlist (curry mk_forall) fvs
                               (mk_geq(mk_comb(f,tm1),tm2))) in
    mk_comb(inst [fty,aty] gabs,bod);;

let list_mk_gabs(vs,bod) = itlist (curry mk_gabs) vs bod;;

let strip_gabs = splitlist dest_gabs;;

(* ------------------------------------------------------------------------- *)
(* Syntax for let terms.                                                     *)
(* ------------------------------------------------------------------------- *)

let dest_let tm =
  try let l,aargs = strip_comb tm in
      if fst(dest_const l) <> "LET" then fail() else
      let vars,lebod = strip_gabs (hd aargs) in
      let eqs = zip vars (tl aargs) in
      let le,bod = dest_comb lebod in
      if fst(dest_const le) = "LET_END" then eqs,bod else fail()
  with Failure _ -> failwith "dest_let: not a let-term";;

let is_let = can dest_let;;

let mk_let(assigs,bod) =
  let lefts,rights = unzip assigs in
  let lend = mk_comb(mk_const("LET_END",[type_of bod,aty]),bod) in
  let lbod = list_mk_gabs(lefts,lend) in
  let ty1,ty2 = dest_fun_ty(type_of lbod) in
  let ltm = mk_const("LET",[ty1,aty; ty2,bty]) in
  list_mk_comb(ltm,lbod::rights);;

(* ------------------------------------------------------------------------- *)
(* Constructors and destructors for finite types.                            *)
(* ------------------------------------------------------------------------- *)

let mk_finty:num->hol_type =
  let rec finty n =
    if n =/ num_1 then mk_type("1",[]) else
    mk_type((if Num.mod_num n num_2 =/ num_0 then "tybit0" else "tybit1"),
            [finty(Num.quo_num n num_2)]) in
  fun n ->
    if not(is_integer_num n) || n </ num_1 then failwith "mk_finty" else
    finty n;;

let rec dest_finty:hol_type->num =
  function
    Tyapp("1",_) -> num_1
  | Tyapp("tybit0",[ty]) -> dest_finty ty */ num_2
  | Tyapp("tybit1",[ty]) -> succ_num (dest_finty ty */ num_2)
  | _ -> failwith "dest_finty";;

(* ------------------------------------------------------------------------- *)
(* Useful function to create stylized arguments using numbers.               *)
(* ------------------------------------------------------------------------- *)

let make_args =
  let rec margs n s avoid tys =
    if tys = [] then [] else
    let v = variant avoid (mk_var(s^(string_of_int n),hd tys)) in
    v::(margs (n + 1) s (v::avoid) (tl tys)) in
  fun s avoid tys ->
    if length tys = 1 then
      [variant avoid (mk_var(s,hd tys))]
    else
      margs 0 s avoid tys;;

(* ------------------------------------------------------------------------- *)
(* Director strings down a term.                                             *)
(* ------------------------------------------------------------------------- *)

let find_path =
  let rec find_path p tm =
    if p tm then [] else
    if is_abs tm then "b"::(find_path p (body tm)) else
    try "r"::(find_path p (rand tm))
    with Failure _ -> "l"::(find_path p (rator tm)) in
  fun p tm -> implode(find_path p tm);;

let follow_path =
  let rec follow_path s tm =
    match s with
      [] -> tm
    | "l"::t -> follow_path t (rator tm)
    | "r"::t -> follow_path t (rand tm)
    | _::t -> follow_path t (body tm) in
  fun s tm -> follow_path (explode s) tm;;

(* ------------------------------------------------------------------------- *)
(* Considering a term as a propositional formula and returning atoms.        *)
(* ------------------------------------------------------------------------- *)

let atoms =
  let rec atoms acc tm =
    match tm with
      Comb(Comb(Const("/\\",_),l),r)
    | Comb(Comb(Const("\\/",_),l),r)
    | Comb(Comb(Const("==>",_),l),r)
    | Comb(Comb(Const("=",Tyapp("fun",[Tyapp("bool",[]);_])),l),r) ->
          atoms (atoms acc l) r
    | Comb(Const("~",_),l) -> atoms acc l
    | _ -> (tm |-> ()) acc in
  fun tm -> if type_of tm <> bool_ty then failwith "atoms: not Boolean"
            else foldl (fun a x y -> x::a) [] (atoms undefined tm);;
