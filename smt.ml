(* ========================================================================= *)
(* A simple SMT-style prover as a derived rule: a SAT solver combined with   *)
(* solvers for theories and with instantiation of quantified formulas.       *)
(*                                                                           *)
(*      SMT : thm list -> term -> thm                                        *)
(*      GEN_SMT : int -> thm list -> term -> thm                             *)
(*      SMT_TAC, ASM_SMT_TAC : thm list -> tactic                            *)
(*                                                                           *)
(* These are used like MESON, MESON_TAC and ASM_MESON_TAC, but are meant for *)
(* goals that combine propositional structure with equality and arbitrary    *)
(* functions, linear arithmetic over the natural numbers, integers and       *)
(* reals, the constructors of recursive types, and some simple reasoning     *)
(* with quantifiers. It is all done here in OCaml with no external tools,    *)
(* and the results are derived by primitive inference in the usual way, so   *)
(* nothing below needs to be trusted.                                        *)
(*                                                                           *)
(* The method is the usual "lazy" one. The negation of the goal is asserted  *)
(* and the SAT solver of "sat.ml" looks for an assignment of truth values to *)
(* the atomic formulas making it true. Each assignment found is examined by  *)
(* the theory solvers, which see the atoms as statements about their         *)
(* theories. Congruence closure, for equality and arbitrary functions, is    *)
(* done here, as is the treatment of functions given by abstractions         *)
(* (f = (\x. t[x]) gives !x. f x = t[x]). Support for other theories is set  *)
(* up as they are developed, in the files concerned:                         *)
(*                                                                           *)
(*  - pairs ("pair.ml") and lists ("lists.ml"), by lemmas;                   *)
(*  - constructors of recursive types, distinct and injective                *)
(*    ("ind_types.ml");                                                      *)
(*  - evaluation of numerals ("calc_num.ml", "calc_rat.ml", "int.ml");       *)
(*  - linear arithmetic over the reals and the natural numbers, with the     *)
(*    solver for it ("calc_rat.ml"), and over the integers ("int.ml");       *)
(*  - the basic operations on sets ("sets.ml"), by lemmas.                   *)
(*                                                                           *)
(* A solver that finds the assignment impossible returns a theorem saying    *)
(* so, which is given to the SAT solver as a new clause, and the search      *)
(* continues. When no assignments are left, the SAT solver's refutation is   *)
(* replayed as a HOL proof. Solvers may also return other clauses, e.g.      *)
(* |- x = y \/ x < y \/ y < x to make the SAT solver consider those cases,   *)
(* and this is how they cooperate in the manner of Nelson and Oppen: the     *)
(* arithmetic solver is told the equalities found by congruence closure,     *)
(* and in return reports any equalities it implies between terms that occur  *)
(* as arguments of other functions.                                          *)
(*                                                                           *)
(* A quantified formula is an atom like any other to the SAT solver. When    *)
(* (!x. P[x]) is true in an assignment, instances P[t] are added (and when   *)
(* it is false, ~P[v] for a new variable v; dually for ?). If the formula    *)
(* needing such a witness arose itself as part of an instance, say as        *)
(* (?y. Q[t,y]) from !x. ... (?y. Q[x,y]) ..., then the witness is f t for a *)
(* new function f that goes with that part of the formula (a Skolem          *)
(* function), so that equal instances have equal witnesses.                  *)
(*                                                                           *)
(* If no new terms of the type of x can arise from instances (roughly: no    *)
(* function applied to a quantified variable gives a result of that type),   *)
(* then all the terms t of that type in the problem are used, and that is    *)
(* enough: no search is needed. So for example the following is immediate:   *)
(*                                                                           *)
(*      SMT[] `(!i:A. x i < 10) ==> (!i:A. x i + 1 <= 12)`                   *)
(*                                                                           *)
(* Otherwise instances are found by matching subterms of P[x] against the    *)
(* terms that have arisen, modulo the current congruence closure, as in      *)
(* Simplify and later SMT solvers. This is incomplete but often finds what   *)
(* is wanted. Theorems given to SMT are used in the same way, with their     *)
(* type variables instantiated as well, even those that a theory solver      *)
(* could prove, since their instances bring in the terms that matter. Only   *)
(* instances that are not already true in the assignment are added. When     *)
(* matching finds none, a last resort is tried on the formulas of the        *)
(* problem and the theorems given: the hypotheses of a formula (as in        *)
(* P[x] /\ ... ==> Q[x]) are matched against the terms that have arisen,     *)
(* and other variables are given the terms of the original problem in turn;  *)
(* a variable that stands for a predicate, as in an induction scheme, also   *)
(* the bodies of the quantified formulas there. If that too finds nothing,   *)
(* instances are made as in resolution, by unifying a positive literal of    *)
(* one formula with a negative literal of another. The test against the      *)
(* assignment and these last steps follow the first-order prover of Chris    *)
(* Walton's QILean project.                                                  *)
(*                                                                           *)
(* A formula in which a hypothesis equates a quantified variable to a term,  *)
(* such as !y. (?x. y = f x /\ P x) ==> Q y, is used as well in the form     *)
(* that the one-point rule gives it, here !x. P x ==> Q (f x): the instances *)
(* wanted of the first have terms f a for y that need not occur anywhere,    *)
(* while those of the second are found by matching.                          *)
(*                                                                           *)
(* Support for a theory is added in these ways, as the files named above do: *)
(*                                                                           *)
(*  - a solver, added to the list smt_theories: a function that is given     *)
(*    the literals of an assignment and returns theorems refuting them or    *)
(*    otherwise constraining them;                                           *)
(*                                                                           *)
(*  - lemmas to be instantiated by matching, added by extend_smt_lemmas,     *)
(*    which is enough for e.g. FST and SND, or membership in a union;        *)
(*                                                                           *)
(*  - rules for the simplification that every formula gets first, added by   *)
(*    extend_smt_rewrites, extend_smt_convs and extend_smt_values.           *)
(*                                                                           *)
(* The combination of theory solvers by exchange of equalities follows the   *)
(* "decision" library for hol90 by Richard Boulton ("Combining Decision      *)
(* Procedures in the HOL System", TPHOLs 1995), itself based on Nelson and   *)
(* Oppen. The representation of clauses is that of the Minisat interface     *)
(* (Hasan Amjad), the linear arithmetic is adapted from the prover behind    *)
(* REAL_ARITH, and the treatment of quantified variables over types with     *)
(* finitely many terms is the idea of Pascal Fontaine and Pascal Gribomont.  *)
(* ========================================================================= *)

needs "sat.ml";;

(* ------------------------------------------------------------------------- *)
(* Settings (the limit on conflicts in the search is sat_max_conflicts).     *)
(* The limit on the clauses added in a call is an argument of GEN_SMT, and   *)
(* smt_max_instances is what SMT and the tactics give it.                    *)
(* ------------------------------------------------------------------------- *)

let smt_verbose = ref false;;           (* report statistics for each call  *)
let smt_trace = ref false;;             (* print each clause that is added  *)
let smt_max_instances = ref 20000;;     (* limit on clauses added, for SMT  *)
let smt_depth = ref 5;;                 (* limit on chains of instances     *)
let smt_max_branches = ref 30;;         (* limit on splits for integrality  *)

(* ------------------------------------------------------------------------- *)
(* The working state that outlives the prover state of one call (the count   *)
(* of splits for integrality, against smt_max_branches, and the timings      *)
(* reported when smt_verbose is set) is domain-local, so that SMT can run in *)
(* several domains at once. smt_branches() is the number of splits made by   *)
(* the latest call of SMT in the current domain.                             *)
(* ------------------------------------------------------------------------- *)

let smt_branch_count = Multicore.Local.make (fun () -> ref 0);;

let smt_branches() = !(Multicore.Local.get smt_branch_count);;

(* ------------------------------------------------------------------------- *)
(* The prover state: the SAT solver together with a table of terms. Every    *)
(* term that arises is given a number, with combinations determined by the   *)
(* numbers of rator and rand (so the table is in effect hash-consed), and    *)
(* the propositional variable for a formula is recorded against its number.  *)
(* Abstractions and numerals are not broken down. Terms other than rators    *)
(* are also listed by type and by head function, for use in instantiation,   *)
(* and each term has a "generation": 0 for the terms of the original         *)
(* problem, and otherwise the generation of the instance introducing it.     *)
(* The abstraction under a quantifier is not listed with the terms of its    *)
(* type but kept apart, and a value that came from evaluating something in   *)
(* an instance (16 from 2 EXP 4) is not listed at all: neither is to be put  *)
(* for a variable as a matter of course, or instances would breed instances  *)
(* without end.                                                              *)
(*                                                                           *)
(* Each variable has a kind: 0 for an atom, 1-5 for a formula built by       *)
(* /\, \/, ==>, <=> or a conditional (with the literals of its parts), and   *)
(* 6 for T or F. Each asserted clause is also kept as a "root": literals     *)
(* that guard it and literals one of which must then hold.                   *)
(* ------------------------------------------------------------------------- *)

type smt_quant =
 {qvars : term list;                    (* variables to instantiate         *)
  qthm : thm;                           (* theorem with those free          *)
  qpats : term list;                    (* subterms usable as patterns      *)
  qfuns : term list;                    (* variables used only as functions *)
  qpoly : bool;                         (* can types be instantiated too?   *)
  qenum : bool};;                       (* try all terms in the last resort? *)

type smt_state =
 {sat : sat_solver;
  limit : int;                          (* on the clauses added in the call *)
  leaves : (term,int) Hashtbl.t;
  combs : (int * int,int) Hashtbl.t;
  tids : (term,int) Hashtbl.t;          (* numbers of terms looked up       *)
  mutable nterms : int;
  mutable tterm : term array;           (* term number: the term            *)
  mutable trator : int array;           (* term number: rator or -1         *)
  mutable trand : int array;            (* term number: rand or -1          *)
  mutable tvar : int array;             (* term number: variable or -1      *)
  mutable tgen : int array;             (* term number: generation          *)
  mutable tused : bool array;           (* term number: listed below?       *)
  bytype : (hol_type,int list ref) Hashtbl.t;
  byhead : (string,int list ref) Hashtbl.t;
  binders : (hol_type,int list ref) Hashtbl.t;  (* bodies of quantifiers    *)
  computed : (term,unit) Hashtbl.t;     (* values that evaluation produced  *)
  mutable gen : int;                    (* generation of terms being added  *)
  mutable boolargs : int list;          (* boolean arguments of functions   *)
  mutable forced : int list;            (* literals always to be relevant   *)
  mutable opened : term list;           (* Boolean arguments made relevant  *)
  mutable vtid : int array;             (* variable: its term number        *)
  mutable vkind : int array;            (* variable: kind as above          *)
  mutable vargs : int list array;       (* variable: literals of the parts  *)
  mutable roots : (int list * int list) array;
  mutable nroots : int;
  known : (int list,unit) Hashtbl.t;    (* the clauses asserted so far      *)
  mutable growing : hol_type list;      (* types that may get new terms     *)
  quants : (int,smt_quant) Hashtbl.t;   (* variable: how to instantiate it  *)
  mutable lemmas : smt_quant list;      (* general lemmas to instantiate    *)
  insts : (int * int list *             (* instances made: owner, the terms *)
           (hol_type * hol_type) list,unit) Hashtbl.t;  (* and types put in *)
  plans : (int * bool,term list *       (* owner: how to find its instances *)
           ((term * term list) list * term list * term list list)) Hashtbl.t;
  mutable skolems : (term * thm) list;  (* witnesses with existence thms    *)
  rules : (string,term list * thm) Hashtbl.t; (* for Skolem functions       *)
  mutable depth : int;                  (* bound on generations matched     *)
  mutable postponed : bool;             (* were matches lost to the bound?  *)
  mutable fresh : int;                  (* number of the next new variable  *)
  mutable nchecks : int;
  mutable nlemmas : int};;

let smt_create limit =
 {sat = sat_create(); limit = limit; leaves = Hashtbl.create 1000;
  combs = Hashtbl.create 1000; tids = Hashtbl.create 1000; nterms = 0;
  tterm = [||]; trator = [||];
  trand = [||]; tvar = [||]; tgen = [||]; tused = [||];
  bytype = Hashtbl.create 100; byhead = Hashtbl.create 100;
  binders = Hashtbl.create 20; computed = Hashtbl.create 20; gen = 0;
  boolargs = []; forced = []; opened = []; vtid = [||]; vkind = [||];
  vargs = [||];
  roots = [||]; nroots = 0; known = Hashtbl.create 1000; growing = [];
  quants = Hashtbl.create 100; lemmas = []; insts = Hashtbl.create 1000;
  plans = Hashtbl.create 100;
  skolems = []; rules = Hashtbl.create 100; depth = 1; postponed = false;
  fresh = 1; nchecks = 0; nlemmas = 0};;

(* ------------------------------------------------------------------------- *)
(* A new variable. The variables made in a call are numbered upwards (as by  *)
(* genvars) from an index set at its start, which is beyond those of all the *)
(* variables of the problem and of the lemmas: so they are distinct from     *)
(* those and from each other, and the same whenever the call is repeated.    *)
(* ------------------------------------------------------------------------- *)

let smt_genvar st ty =
  let n = st.fresh in
  st.fresh <- n + 1; mk_genvar(n,ty);;

let smt_newterm st tm i j =
  let k = st.nterms in
  st.nterms <- k + 1;
  st.tterm <- sat_grow st.tterm k tm;
  st.trator <- sat_grow st.trator k (-1);
  st.trand <- sat_grow st.trand k (-1);
  st.tvar <- sat_grow st.tvar k (-1);
  st.tgen <- sat_grow st.tgen k 0;
  st.tused <- sat_grow st.tused k false;
  st.tterm.(k) <- tm; st.trator.(k) <- i; st.trand.(k) <- j;
  st.tgen.(k) <- if i < 0 then st.gen
                 else max st.gen (max st.tgen.(i) st.tgen.(j));
  k;;

(* ------------------------------------------------------------------------- *)
(* The number of a term, entering it in the table if it is new. Abstractions *)
(* are identified up to alpha-conversion, by renaming the bound variables in *)
(* a standard way (sat_alpha) before looking them up.                        *)
(* ------------------------------------------------------------------------- *)

let rec smt_tid st tm =
  let k = try Hashtbl.find st.tids tm with Not_found ->
          let k = smt_rator_tid st tm in Hashtbl.add st.tids tm k; k in
  if not st.tused.(k) then
   (let add tab key =
      try let r = Hashtbl.find tab key in r := k :: !r
      with Not_found -> Hashtbl.add tab key (ref [k]) in
    st.tused.(k) <- true;
    if not (Hashtbl.mem st.computed tm) then add st.bytype (type_of tm);
    match fst(strip_comb tm) with
      Const(s,_) | Var(s,_) when is_comb tm -> add st.byhead s
    | _ -> ());
  k

and smt_rator_tid st tm =
  match tm with
    Comb(f,x) when (match f with Const("NUMERAL",_) -> false | _ -> true) ->
      let i = smt_rator_tid st f in
      (* The body of a quantifier is kept apart from the terms of its type *)
      let j = match f with
                Const(("!" | "?"),_) ->
                  let j = smt_rator_tid st x in
                  let ty = type_of x in
                  let r = try Hashtbl.find st.binders ty with Not_found ->
                          let r = ref [] in Hashtbl.add st.binders ty r; r in
                  if not (mem j (!r)) then r := j :: !r;
                  j
              | _ -> smt_tid st x in
      (try Hashtbl.find st.combs (i,j) with Not_found ->
       let k = smt_newterm st tm i j in
       Hashtbl.add st.combs (i,j) k;
       if type_of x = bool_ty &&
          (match fst(strip_comb f) with
             Const(("/\\" | "\\/" | "==>" | "~" | "=" | "COND"),_) -> false
           | _ -> true)
       then st.boolargs <- j::st.boolargs;
       k)
  | _ ->
      let tm' = sat_alpha tm in
      (try Hashtbl.find st.leaves tm' with Not_found ->
       let k = smt_newterm st tm (-1) (-1) in
       Hashtbl.add st.leaves tm' k;
       if is_abs tm then ignore(smt_ground st [] tm);
       k)

(* ------------------------------------------------------------------------- *)
(* Enter in the table the subterms of an abstraction that do not involve its *)
(* bound variables (nor the others in bvs): these also count as terms of the *)
(* problem. Returns whether the term itself involves those variables.        *)
(* ------------------------------------------------------------------------- *)

and smt_ground st bvs tm =
  match tm with
    Var(_,_) -> mem tm bvs
  | Const(_,_) -> false
  | Abs(v,b) ->
      if smt_ground st (v::bvs) b
      then exists (fun u -> vfree_in u tm) bvs
      else (ignore(smt_tid st b); false)
  | Comb(f,x) ->
      let hf = smt_ground st bvs f in
      let hx = smt_ground st bvs x in
      if hf && not hx then ignore(smt_tid st x)
      else if hx && not hf then ignore(smt_rator_tid st f);
      hf || hx;;

(* ------------------------------------------------------------------------- *)
(* The same, but only for terms already in the table (else Not_found).       *)
(* ------------------------------------------------------------------------- *)

let rec smt_tid_old st tm =
  try Hashtbl.find st.tids tm with Not_found ->
  let k = match tm with
            Comb(f,x)
            when (match f with Const("NUMERAL",_) -> false | _ -> true) ->
              let i = smt_tid_old st f in
              Hashtbl.find st.combs (i,smt_tid_old st x)
          | _ -> Hashtbl.find st.leaves (sat_alpha tm) in
  Hashtbl.add st.tids tm k; k;;

let rec smt_lit_old st tm =
  match tm with
    Comb(Const("~",_),t) -> smt_lit_old st t lxor 1
  | _ -> let v = st.tvar.(smt_tid_old st tm) in
         if v < 0 then raise Not_found else 2 * v;;

(* ------------------------------------------------------------------------- *)
(* The literal for a formula: its variable is recorded against the number of *)
(* the formula as a term, and the clauses that define the variable of a      *)
(* formula built by a propositional connective are added by sat_define.      *)
(* ------------------------------------------------------------------------- *)

let rec smt_lit st tm =
  match tm with
    Comb(Const("~",_),t) -> smt_lit st t lxor 1
  | _ ->
    let i = smt_tid st tm in
    if st.tvar.(i) >= 0 then 2 * st.tvar.(i) else
    let v = sat_newvar st.sat tm in
    st.tvar.(i) <- v;
    st.vtid <- sat_grow st.vtid v i; st.vtid.(v) <- i;
    st.vkind <- sat_grow st.vkind v 0;
    st.vargs <- sat_grow st.vargs v [];
    let k,args = sat_define st.sat (smt_lit st) v tm in
    st.vkind.(v) <- k; st.vargs.(v) <- args;
    2 * v;;

(* ------------------------------------------------------------------------- *)
(* The clauses of a theorem A |- p, one for each conjunct of p. Each is      *)
(* given as the literals for the terms gs, which should be hypotheses that   *)
(* are to be part of the clause (other hypotheses are just carried along),   *)
(* the literals of the conjunct, and the corresponding theorem.              *)
(* ------------------------------------------------------------------------- *)

let smt_clauses =
  let f = `F` in
  fun (lit:term->int) gs th ->
    let guards = map lit gs in
    map (fun th' ->
      let tm = concl th' in
      guards,(if tm = f then [] else map lit (sat_disjuncts tm)),th')
     (SAT_CONJUNCTS th);;

let smt_clause_key (guards,disjs,_) =
  setify(map (fun l -> l lxor 1) guards @ disjs);;

(* ------------------------------------------------------------------------- *)
(* Assert a theorem in that way. If "fix" is true the hypotheses gs are in   *)
(* their natural form and need converting to the form used for clauses.      *)
(* ------------------------------------------------------------------------- *)

let smt_assert =
  let f = `F` in
  fun st gs fix th ->
    List.iter (fun ((guards,disjs,th') as c) ->
      let key = smt_clause_key c in
      if not (Hashtbl.mem st.known key) then
       (Hashtbl.add st.known key ();
        if disjs <> [] then
         (st.roots <- sat_grow st.roots st.nroots ([],[]);
          st.roots.(st.nroots) <- (guards,disjs);
          st.nroots <- st.nroots + 1);
        sat_addclause st.sat key (Sat_thm(lazy
         (let tm = concl th' in
          let th'' = if tm = f then th' else EQ_MP (SAT_FALSIFY tm) th' in
          if fix then SAT_LITFIX th'' else th'')))))
     (smt_clauses (smt_lit st) gs th);;

(* ------------------------------------------------------------------------- *)
(* Would asserting a theorem, with all its hypotheses as literals, give      *)
(* anything new?                                                             *)
(* ------------------------------------------------------------------------- *)

let smt_isnew st th =
  try exists (fun c -> not (Hashtbl.mem st.known (smt_clause_key c)))
             (smt_clauses (smt_lit_old st) (hyp th) th)
  with Not_found -> true;;

(* ------------------------------------------------------------------------- *)
(* Given a full assignment, find a subset of the atoms whose values are      *)
(* enough to make every root hold, working down from the roots. If a root's  *)
(* guards are all relevant (and so true), one true literal of the rest is    *)
(* made relevant; relevance of a formula passes to enough of its parts to    *)
(* determine its value. Some formulas are always relevant: those that occur  *)
(* as arguments of functions, so that congruence closure knows their values. *)
(* Returns the relevant variables with their values.                         *)
(* ------------------------------------------------------------------------- *)

let smt_relevant st =
  let s = st.sat in
  let rel = Array.make s.nvars false in
  let holds l = s.value.(l) = 1 in
  let tl l = if holds l then l else l lxor 1 in
  let rec mark l =
    let v = l lsr 1 in
    if not rel.(v) then
     (rel.(v) <- true;
      let pos = l land 1 = 0 in
      match st.vkind.(v),st.vargs.(v) with
        1,[a;b] -> if pos then (mark a; mark b)
                   else pick [a lxor 1; b lxor 1]
      | 2,[a;b] -> if pos then pick [a;b]
                   else (mark (a lxor 1); mark (b lxor 1))
      | 3,[a;b] -> if pos then pick [a lxor 1; b]
                   else (mark a; mark (b lxor 1))
      | 4,[a;b] -> mark (tl a); mark (tl b)
      | 5,[a;b;c] -> mark (tl c); mark (tl (if holds c then a else b))
      | _ -> ())
  and pick ls =
    let ts = filter holds ls in
    if not (exists (fun l -> rel.(l lsr 1)) ts) then mark (hd ts) in
  List.iter (fun l -> mark (tl l)) st.forced;
  let progress = ref true in
  while !progress do
    progress := false;
    for i = 0 to st.nroots - 1 do
      let guards,disjs = st.roots.(i) in
      if forall (fun l -> holds l && rel.(l lsr 1)) guards &&
         not (exists (fun l -> holds l && rel.(l lsr 1)) disjs)
      then (pick disjs; progress := true)
    done
  done;
  let vars = ref [] in
  for v = s.nvars - 1 downto 0 do
    if rel.(v) && st.vkind.(v) < 6 then vars := (v,holds(2 * v)) :: !vars
  done;
  !vars;;

(* ------------------------------------------------------------------------- *)
(* Congruence closure of the relevant formulas, over their subterms. One of  *)
(* the form s = t that is true merges s and t; any other is merged with T or *)
(* F according to its value.                                                 *)
(* Combinations are merged when their rators and their rands are. Each merge *)
(* is recorded as an edge between the two terms in a forest, labelled with   *)
(* the atom responsible (or -1 for a congruence), from which a proof of      *)
(* equality of any two terms in a class can be read off.                     *)
(*                                                                           *)
(* Returns a function giving the representative of a term's class, a         *)
(* function proving two terms equal (with the atoms used as hypotheses), and *)
(* theorems refuting the atoms if they are contradictory: T equal to F, or   *)
(* the two sides of a false equation equal. It also returns any Boolean      *)
(* terms that are arguments of functions but are equal to neither T nor F,   *)
(* and finally functions on term numbers giving the class and its members.   *)
(* ------------------------------------------------------------------------- *)

let smt_cc =
  let t = `T` and f = `F` and nt = `~T` and nf = `~F` in
  let pth_nt = TAUT `~T <=> F` and pth_nf = TAUT `~F <=> T` in
  fun st atoms ->
    let s = st.sat in
    let tt = smt_tid st t in
    let ff = smt_tid st f in
    (* The Boolean arguments of functions, and what any of them negates *)
    let rec unneg i acc =
      if mem i acc then acc else
      match st.tterm.(i) with
        Comb(Const("~",_),_) -> unneg st.trand.(i) (i::acc)
      | _ -> i::acc in
    let bargs = itlist unneg st.boolargs [] in
    let negs = exists (fun i -> is_neg st.tterm.(i)) bargs in
    let tnt = if negs then smt_tid st nt else -1
    and tnf = if negs then smt_tid st nf else -1 in
    let sides i = st.trand.(st.trator.(i)),st.trand.(i) in
    let ends = Array.of_list(map (fun (v,b) ->
      let i = st.vtid.(v) in
      if b && is_eq s.vterm.(v) then sides i
      else i,(if b then tt else ff)) atoms)
    and atoms = Array.of_list atoms in
    let n = st.nterms in
    let active = Array.make n false
    and uf = Array.init n (fun i -> i) and size = Array.make n 1
    and uses = Array.make n [] and sigs = Hashtbl.create 1000
    and parent = Array.make n (-1) and label = Array.make n (-1) in
    let rec find i =
      let j = uf.(i) in
      if j = i then i else (let k = find j in uf.(i) <- k; k) in
    let rec activate i =
      if not active.(i) then
       (active.(i) <- true;
        let j = st.trator.(i) in
        if j >= 0 then
         (let k = st.trand.(i) in
          activate j; activate k;
          uses.(j) <- i::uses.(j); uses.(k) <- i::uses.(k);
          Hashtbl.add sigs (j,k) i)) in
    let rec reroot i j l =
      let i' = parent.(i) and l' = label.(i) in
      parent.(i) <- j; label.(i) <- l;
      if i' >= 0 then reroot i' i l' in
    let rec merge todo =
      match todo with
        [] -> ()
      | (a,b,l)::rest ->
          let ra = find a and rb = find b in
          if ra = rb then merge rest else
          let ra,rb = if size.(ra) <= size.(rb) then ra,rb else rb,ra in
          reroot a b l;
          uf.(ra) <- rb; size.(rb) <- size.(rb) + size.(ra);
          let more = itlist (fun p acc ->
            let key = find st.trator.(p),find st.trand.(p) in
            try let q = Hashtbl.find sigs key in
                if find q = find p then acc else (p,q,-1)::acc
            with Not_found -> Hashtbl.add sigs key p; acc) uses.(ra) rest in
          uses.(rb) <- List.rev_append uses.(ra) uses.(rb);
          merge more in
    let is_diseq i =
      not (snd atoms.(i)) && is_eq s.vterm.(fst atoms.(i)) in
    activate tt; activate ff;
    Array.iter (fun (a,b) -> activate a; activate b) ends;
    (* A Boolean term that is an argument of a function needs the value T or
       F. The merges below do not give one to an equation (a true one just
       has its sides merged), nor to a negation, which is not an atom: so
       merge such an equation with its value, and ~T with F and ~F with T,
       when congruence does the rest. Each of these merges has a theorem,
       kept in "extras", and the label -2 - k for the k'th of them *)
    let extras =
      if bargs = [] then [||] else
      Array.of_list
       ((if negs then [tnt,ff,pth_nt; tnf,tt,pth_nf] else []) @
        mapfilter (fun (v,b) ->
          let tm = s.vterm.(v) in
          if not (is_eq tm) then fail() else
          let e = st.vtid.(v) in
          if not (mem e bargs) then fail() else
          if b then e,tt,EQT_INTRO(ASSUME tm)
          else e,ff,EQF_INTRO(ASSUME(mk_neg tm))) (Array.to_list atoms)) in
    Array.iter (fun (a,b,_) -> activate a; activate b) extras;
    Array.iteri (fun i (a,b) ->
      if a <> b && not (is_diseq i) then merge [a,b,i]) ends;
    Array.iteri (fun k (a,b,_) -> merge [a,b,-2 - k]) extras;
    let memo = Array.make n None in
    (* The equations along the path from a to b in the forest *)
    let rec chain a b =
      let rec ancestors i acc =
        if i < 0 then acc else ancestors parent.(i) (i::acc) in
      let rec common l1 l2 c =
        match l1,l2 with
          (h1::t1),(h2::t2) when h1 = h2 -> common t1 t2 h1
        | _ -> c in
      let c = common (ancestors a []) (ancestors b []) (-1) in
      if c < 0 then failwith "smt_cc: chain" else
      let rec path i = if i = c then [] else edge i::path parent.(i) in
      path a @ rev(map SYM (path b))
    and explain a b =
      if a = b then REFL st.tterm.(a) else end_itlist TRANS (chain a b)
    and edge i =
      match memo.(i) with
        Some th -> th
      | None ->
          let j = parent.(i) and l = label.(i) in
          let th =
            if l < -1 then
              let a,_,th = extras.(-2 - l) in
              if a = i then th else SYM th
            else if l < 0 then
              MK_COMB(explain st.trator.(i) st.trator.(j),
                      explain st.trand.(i) st.trand.(j))
            else
              let v,b = atoms.(l) in
              let tm = s.vterm.(v) in
              let th = if not b then EQF_INTRO(ASSUME(mk_neg tm))
                       else if is_eq tm then ASSUME tm
                       else EQT_INTRO(ASSUME tm) in
              if fst ends.(l) = i then th else SYM th in
          memo.(i) <- Some th; th in
    let lookup tm =
      let i = smt_tid_old st tm in
      if i < n && active.(i) then i else raise Not_found in
    let rep tm = try st.tterm.(find(lookup tm)) with Not_found -> tm
    and prove_eq l r =
      try let a = lookup l and b = lookup r in
          if find a = find b then explain a b else failwith "smt_cc: prove_eq"
      with Not_found -> failwith "smt_cc: prove_eq" in
    let open_bools = mapfilter (fun i ->
      if active.(i) && find i <> find tt && find i <> find ff
      then st.tterm.(i) else fail()) (setify st.boolargs) in
    let contr =
      if find tt = find ff then [EQ_MP (explain tt ff) TRUTH] else
      let rec first i =
        if i >= Array.length ends then [] else
        if is_diseq i then
          let tm = s.vterm.(fst atoms.(i)) in
          let a,b = sides st.vtid.(fst atoms.(i)) in
          if find a <> find b then first (i + 1) else
          if a = b then [EQ_MP (EQF_INTRO(ASSUME(mk_neg tm))) (REFL(lhand tm))]
          else
            (* The equations a = m1, m1 = m2, ..., mk = b along the path show
               a = b. Return this as a sequence of steps a = m(j-1), m(j-1) =
               m(j) |- a = m(j), so that the intermediate equations a = m(j)
               become available to the SAT solver in later refutations *)
            let ths = chain a b in
            let th1 = hd ths in
            snd(rev_itlist (fun th (prev,acc) ->
                  let th' = TRANS prev th in ASSUME(concl th'),th'::acc)
                (tl ths) (th1,if tl ths = [] then [th1] else []))
        else first (i + 1) in
      first 0 in
    let classes = lazy
     (let c = Array.make n [] in
      for i = n - 1 downto 0 do
        if active.(i) then (let r = find i in c.(r) <- i::c.(r))
      done; c) in
    let find' i = if i < n && active.(i) then find i else i
    and members i =
      if i < n && active.(i) then (Lazy.force classes).(find i) else [i] in
    rep,prove_eq,contr,open_bools,(find',members);;

(* ------------------------------------------------------------------------- *)
(* Quantifiers. A quantified formula is just an atom to the SAT solver, and  *)
(* is dealt with according to the value it is given. One that needs a        *)
(* witness, i.e. (?x. P[x]) when true or (!x. P[x]) when false, gets a new   *)
(* variable v for it and the assumption (?x. P[x]) ==> P[v] or respectively  *)
(* ~(!x. P[x]) ==> ~P[v]; since the corresponding |- ?v. ... is a theorem,   *)
(* the assumption can be removed from the final result by CHOOSE.            *)
(* ------------------------------------------------------------------------- *)

let SMT_WITNESS =
  let pth_ex = prove
   (`!P:A->bool. ?y. (?) P ==> P y`,
    GEN_TAC THEN
    GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV) [GSYM ETA_AX] THEN
    MESON_TAC[])
  and pth_all = prove
   (`!P:A->bool. ?y. ~((!) P) ==> ~P y`,
    GEN_TAC THEN
    GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV o RAND_CONV)
     [GSYM ETA_AX] THEN
    MESON_TAC[])
  and pth_neg = UNDISCH(TAUT `(p <=> F) ==> ~p`) and p = `p:bool` in
  fun (gv:hol_type->term) tm ->
    let eth =
      if is_exists tm
      then CONV_RULE (BINDER_CONV(RAND_CONV BETA_CONV))
                     (ISPEC (rand tm) pth_ex)
      else CONV_RULE (BINDER_CONV(RAND_CONV(RAND_CONV BETA_CONV)))
                     (ISPEC (rand tm) pth_all) in
    let y,bod = dest_exists(concl eth) in
    let v = gv(type_of y) in
    let ath = ASSUME(vsubst [v,y] bod) in
    (v,eth),
    (if is_exists tm then tm,UNDISCH ath
     else mk_neg tm,MP ath (INST [tm,p] pth_neg));;

(* ------------------------------------------------------------------------- *)
(* The other case, (!x. P[x]) when true or (?x. P[x]) when false, calls for  *)
(* instances. Starting from the literal, this gives a theorem with the body  *)
(* as conclusion and new variables for all the outer quantified variables.   *)
(* ------------------------------------------------------------------------- *)

let SMT_BODY =
  let rec conv tm =
    (GEN_REWRITE_CONV I [NOT_EXISTS_THM] THENC
     TRY_CONV(BINDER_CONV conv)) tm in
  fun (gv:hol_type->term) tm ->
    let th = if is_neg tm then CONV_RULE conv (ASSUME tm) else ASSUME tm in
    let vs = map (gv o type_of) (fst(strip_forall(concl th))) in
    vs,SPECL vs th;;

(* ------------------------------------------------------------------------- *)
(* Skolem functions. An instance of that body may contain (?y. Q[ts,y])      *)
(* where the body has (?y. Q[xs,y]), with xs the variables bound above it,   *)
(* and if true this needs a witness in its turn (likewise (!y. Q[ts,y]) if   *)
(* false). It is better that this be f ts for a new variable f than          *)
(* another variable, so that instances with equal ts have the same witness.  *)
(* So for each such subformula of the body that may need a witness, this     *)
(* makes a rule: xs with (?y. Q[xs,y]) <=> Q[xs,f xs], or in the other case  *)
(* (!y. Q[xs,y]) <=> Q[xs,f xs], as a theorem. Its hypothesis is that        *)
(* statement for all xs, which is true for some f: f with that theorem is    *)
(* returned too, for use at the end as with SMT_WITNESS. Subformulas of      *)
(* Q[xs,f xs] are treated likewise. smt_rule_key gives a name by which to    *)
(* look for a rule that might apply to a formula, or "" if there is none.    *)
(* ------------------------------------------------------------------------- *)

let rec smt_rule_key vs tm =
  match tm with
    Comb(Const(("!" | "?"),_),Abs(v,p)) -> smt_rule_key (v::vs) p
  | Comb(Const("~",_),p) -> smt_rule_key vs p
  | Comb(Comb(Const(("/\\" | "\\/" | "==>"),_),p),_) -> smt_rule_key vs p
  | _ -> match fst(strip_comb tm) with
           Const(s,_) -> s
         | Var(s,_) as v when not (mem v vs) -> s
         | _ -> "";;

let SMT_SKOLEM =
  let pth_ex = prove
   (`!P:A->bool. (?) P <=> P((@) P)`,
    GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM ETA_AX] THEN
    MESON_TAC[SELECT_AX])
  and pth_all = prove(`!P:A->bool. (!x. P x) <=> ~(?x. ~P x)`,MESON_TAC[])
  and pth_neg = TAUT `~ ~p <=> p` in
  fun (gv:hol_type->term) vs th ->
    let rules = ref [] and sks = ref [] in
    let skolem scope tm =
      let y,q = dest_exists tm in
      let xs = filter (fun v -> vfree_in v tm) scope in
      let lam = list_mk_abs(xs,mk_select(y,q)) in
      let f = gv(type_of lam) in
      let prop = list_mk_forall
       (xs,mk_eq(tm,vsubst [list_mk_comb(f,xs),y] q)) in
      (* |- tm <=> Q[xs,lam xs], and so |- ?f. prop *)
      let eth = CONV_RULE
       (RAND_CONV(BETA_CONV THENC
                  SUBS_CONV[SYM(RIGHT_BETAS xs (REFL lam))]))
       (ISPEC (rand tm) pth_ex) in
      sks := (f,EXISTS (mk_exists(f,prop),lam) (GENL xs eth)) :: !sks;
      SPECL xs (ASSUME prop) in
    (* sign is 1 where the formula is to be true, -1 where false, and 0
       where it may be either; scope lists the variables bound so far *)
    let rec walk sign scope tm =
      match tm with
        Comb(Const("~",_),p) -> walk (-sign) scope p
      | Comb(Comb(Const(("/\\" | "\\/"),_),p),q) ->
          walk sign scope p; walk sign scope q
      | Comb(Comb(Const("==>",_),p),q) ->
          walk (-sign) scope p; walk sign scope q
      | Comb(Comb(Const("=",_),p),q) when type_of p = bool_ty ->
          walk 0 scope p; walk 0 scope q
      | Comb(Const(("!" | "?") as c,_),Abs(x,p)) ->
          (* Instantiated if its value is d, when the body has that value
             too, and given a witness if -d *)
          let d = if c = "!" then 1 else -1 in
          if sign <> -d then walk d (union [x] scope) p;
          if sign <> d then
            let eq = if c = "?" then skolem scope tm else
                     (GEN_REWRITE_CONV I [pth_all] THENC
                      RAND_CONV (skolem scope) THENC
                      GEN_REWRITE_CONV I [pth_neg]) tm in
            let xs = filter (fun v -> vfree_in v tm) scope in
            rules := (smt_rule_key xs tm,(xs,eq)) :: !rules;
            walk (-d) scope (rand(concl eq))
      | _ -> () in
    walk 1 vs (concl th);
    !rules,!sks;;

(* ------------------------------------------------------------------------- *)
(* Subterms of tm usable as patterns to match so as to find values for the   *)
(* variables vs: applications of some function other than a logical one that *)
(* involve those variables, and no variables bound inside tm. The function   *)
(* may itself be one of the variables, but such a pattern is only of use     *)
(* once another pattern has given a value to that variable.                  *)
(* ------------------------------------------------------------------------- *)

let smt_patterns =
  let logical = ["/\\"; "\\/"; "==>"; "~"; "!"; "?"; "?!"] in
  fun vs tm ->
    let rec pats bvs tm acc =
      match tm with
        Abs(v,b) -> pats (v::bvs) b acc
      | Comb(_,_) ->
          let h,args = strip_comb tm in
          let acc' = itlist (pats bvs) (h::args) acc in
          if (match h with
                Const(c,_) -> not (mem c logical)
              | Var(_,_) -> not (mem h bvs)
              | _ -> false) &&
             (vs = [] || exists (fun v -> vfree_in v tm) vs) &&
             not (exists (fun v -> vfree_in v tm) bvs)
          then insert tm acc' else acc'
      | _ -> acc in
    pats [] tm [];;

(* ------------------------------------------------------------------------- *)
(* Does the variable v occur in tm only as a function applied to arguments?  *)
(* Such a variable stands for a predicate or the like, and it may need to be *)
(* given a formula of the problem as its value (see smt_instances).          *)
(* ------------------------------------------------------------------------- *)

let rec smt_applied v tm =
  match tm with
    Comb(f,x) -> x <> v && smt_applied v x && (f = v || smt_applied v f)
  | Abs(_,b) -> smt_applied v b
  | _ -> true;;

let smt_quant poly th vs =
  {qvars = vs; qthm = th; qpats = smt_patterns vs (concl th);
   qfuns = filter (fun v -> can dest_fun_ty (type_of v) &&
                            smt_applied v (concl th)) vs;
   qpoly = poly; qenum = not poly};;

(* ------------------------------------------------------------------------- *)
(* Choose patterns to cover the variables "need": if possible every minimal  *)
(* single pattern that contains them all, each of them a way of finding      *)
(* instances; otherwise one set of patterns that covers as many as possible. *)
(* Some patterns are used only if nothing else will do in either case, and   *)
(* then not one that has a larger instance among them: with m < n as a       *)
(* pattern for |- m < SUC n <=> m = n \/ m < n each instance would give rise *)
(* to another. These are the equations, and for the default lemmas           *)
(* ("strict") also the applications of functions that theory solvers         *)
(* interpret, as listed in smt_interpreted, which would otherwise match far  *)
(* too much. For the formulas of the problem and the theorems given to SMT   *)
(* such a pattern is as good a guide to the instances wanted as any other,   *)
(* provided again that it has no larger instance. The interpreted functions  *)
(* that are commutative are listed in smt_commutative.                       *)
(* ------------------------------------------------------------------------- *)

let smt_interpreted = ref ["="];;

let smt_commutative = ref ["="];;

let smt_triggers =
  let head p = fst(strip_comb p) in
  let singles pats need =
    let l = filter (fun p -> not (mem (head p) need) &&
                             subset need (frees p)) pats in
    map (fun p -> [p])
        (filter (fun p -> not (exists (fun p' -> p' <> p && free_in p' p) l))
                l)
  and several pats need =
    let rec greedy left acc =
      let score p = if mem (head p) left then 0
                    else length(intersect (frees p) left) in
      if left = [] || pats = [] then rev acc,left else
      let best = itlist (fun p b -> if score p > score b then p else b)
                        pats (hd pats) in
      if score best = 0 then rev acc,left
      else greedy (subtract left (frees best)) (best::acc) in
    let ps,left = greedy need [] in
    (if ps = [] then [] else [ps]),left in
  fun strict pats need ->
    let matches p q = can (term_match (subtract (frees p) need) p) q in
    let grows p = exists (fun q -> matches p q && not (matches q p)) pats in
    let plain = filter (fun p ->
      match head p with
        Const("=",_) -> false
      | Const(c,_) when mem c (!smt_interpreted) ->
          not strict && not (grows p)
      | _ -> true) pats in
    match singles plain need with
      _::_ as ts -> ts
    | [] ->
        let rest = filter (not o grows) pats in
        match singles rest need with
          _::_ as ts -> ts
        | [] ->
            let ts,left = several plain need in
            if ts <> [] && left = [] then ts else
            let ts',left' = several rest need in
            if ts = [] || length left' < length left then ts' else ts;;

(* ------------------------------------------------------------------------- *)
(* Routine simplification applied to all formulas before they are used. To   *)
(* start with it is beta-reduction, expansion of unique existence, and       *)
(* removal of truth values. More is added as theories are set                *)
(* up: rewrite rules by extend_smt_rewrites, and conversions, each with a    *)
(* pattern for the terms it applies to, by extend_smt_convs. The constants   *)
(* of a type, such as numerals, are declared by extend_smt_values, which is  *)
(* given a function that recognizes them and conversions that evaluate       *)
(* functions applied to them, e.g. 7 MOD 2.                                  *)
(*                                                                           *)
(* SMT_SIMP_AT_CONV is for a term in which only the subterms containing a    *)
(* term of the list given can need any of that, as when those terms have     *)
(* been put for variables in a formula that was simplified already: the rest *)
(* of it is not looked at. And smt_inert says of a term that putting it for  *)
(* a variable in such a formula gives nothing to do: it is not an            *)
(* abstraction or a value, and not headed by a constant that heads an        *)
(* argument in the pattern of some rule, nor is it a function headed by one  *)
(* that heads such a pattern.                                                *)
(* ------------------------------------------------------------------------- *)

let smt_values =
  let t = `T` and f = `F` in
  ref [fun tm -> tm = t || tm = f];;

let smt_value tm = exists (fun p -> p tm) (!smt_values);;

let smt_simp_net = ref (empty_net:(int * conv) net);;
let smt_simp_heads = ref ([]:string list);;
let smt_simp_ops = ref ([]:string list);;

let smt_inert tm =
  not (is_abs tm || smt_value tm) &&
  (match fst(strip_comb tm) with
     Const(c,_) -> not (mem c (!smt_simp_heads) ||
                        mem c (!smt_simp_ops) && can dest_fun_ty (type_of tm))
   | _ -> true);;

let extend_smt_convs =
  let rec inner tm =
    let h,args = strip_comb tm in
    (match h with
       Const(c,_) -> smt_simp_heads := insert c (!smt_simp_heads)
     | _ -> ());
    List.iter inner args in
  fun convs ->
    List.iter (fun (pat,(conv:conv)) ->
      let h,args = strip_comb pat in
      (match h with
         Const(c,_) -> smt_simp_ops := insert c (!smt_simp_ops)
       | _ -> ());
      List.iter inner args;
      smt_simp_net := net_of_conv pat conv (!smt_simp_net)) convs;;

let extend_smt_rewrites ths =
  extend_smt_convs
   (map (fun th -> lhand(concl th),REWR_CONV th)
        (itlist (mk_rewrites false) ths []));;

let extend_smt_values (recognizer:term->bool) convs =
  smt_values := recognizer :: (!smt_values);
  extend_smt_convs (map (fun (pat,(conv:conv)) ->
    pat,(fun tm ->
      if not (forall smt_value (snd(strip_comb tm))) then fail() else
      try conv tm
      with Division_by_zero | Match_failure _ -> failwith "evaluate")) convs);;

extend_smt_convs [`(\x:A. s:B) t`,BETA_CONV];;

extend_smt_rewrites [EXISTS_UNIQUE_THM; SAT_TRUTH_CLAUSES; COND_CLAUSES];;

let SMT_SIMP_CONV tm = TOP_DEPTH_CONV (REWRITES_CONV (!smt_simp_net)) tm;;

let SMT_SIMP_AT_CONV =
  (* This fails if tm has none of the terms in it *)
  let rec around tms tm =
    if mem tm tms then REFL tm else
    let th =
      match tm with
        Comb(f,x) ->
          (match (try Some(around tms f) with Failure _ -> None) with
             Some th -> MK_COMB(th,try around tms x with Failure _ -> REFL x)
           | None -> AP_TERM f (around tms x))
      | Abs(v,b) -> ABS v (around tms b)
      | _ -> fail() in
    TRANS th (TRY_CONV (REWRITES_CONV (!smt_simp_net) THENC SMT_SIMP_CONV)
                       (rand(concl th))) in
  fun tms -> TRY_CONV (around tms);;

(* ------------------------------------------------------------------------- *)
(* The one-point rule. A formula such as !y. (?x. y = f x /\ P x) ==> Q y    *)
(* is of little use as it stands: the instances wanted have terms f a for y, *)
(* which need not occur anywhere. But it is equivalent to                    *)
(* !x. P x ==> Q (f x). Given a theorem with the variables vs to be          *)
(* instantiated, this returns such consequences of it. For each clause of    *)
(* the formula (the two directions of an equivalence count separately), the  *)
(* quantifiers that range over the clause are brought to the front:          *)
(* universal ones where the formula is to be true, existential ones where    *)
(* false. Then a variable that a hypothesis of the clause equates to a term  *)
(* is replaced by that term. The clauses where this does nothing are left    *)
(* out, as are those it makes trivial.                                       *)
(* ------------------------------------------------------------------------- *)

let SMT_UNWIND =
  let pos_conv = GEN_REWRITE_CONV I
   [LEFT_IMP_EXISTS_THM; RIGHT_IMP_FORALL_THM; LEFT_OR_FORALL_THM;
    RIGHT_OR_FORALL_THM; NOT_EXISTS_THM]
  and neg_conv = GEN_REWRITE_CONV I
   [LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM; NOT_FORALL_THM]
  and refl_conv = GEN_REWRITE_CONV ONCE_DEPTH_CONV [REFL_CLAUSE]
  and t_tm = `T` in
  let rec pull conv tm = TRY_CONV (conv THENC BINDER_CONV (pull conv)) tm in
  let rec pos tm =
    match tm with
      Comb(Const("!",_),Abs(_,_)) -> BINDER_CONV pos tm
    | Comb(Comb(Const("==>",_),_),_) ->
        (COMB2_CONV (RAND_CONV neg) pos THENC pull pos_conv) tm
    | Comb(Comb(Const("\\/",_),_),_) ->
        (BINOP_CONV pos THENC pull pos_conv) tm
    | Comb(Const("~",_),_) -> (RAND_CONV neg THENC pull pos_conv) tm
    | _ -> REFL tm
  and neg tm =
    match tm with
      Comb(Const("?",_),Abs(_,_)) -> BINDER_CONV neg tm
    | Comb(Comb(Const("/\\",_),_),_) ->
        (BINOP_CONV neg THENC pull neg_conv) tm
    | Comb(Const("~",_),_) -> (RAND_CONV pos THENC pull neg_conv) tm
    | _ -> REFL tm in
  (* Whether there is anything to do: a hypothesis that equates a variable
     to a term, in a formula that is to be true or false according to sign *)
  let rec scan sign vs tm =
    match tm with
      Comb(Const("~",_),p) -> scan (not sign) vs p
    | Comb(Comb(Const("==>",_),p),q) when sign ->
        scan false vs p || scan true vs q
    | Comb(Comb(Const("\\/",_),p),q) when sign ->
        scan true vs p || scan true vs q
    | Comb(Comb(Const("/\\",_),p),q) when not sign ->
        scan false vs p || scan false vs q
    | Comb(Const("!",_),Abs(x,p)) when sign -> scan sign (x::vs) p
    | Comb(Const("?",_),Abs(x,p)) when not sign -> scan sign (x::vs) p
    | Comb(Comb(Const("=",_),l),r) when not sign ->
        mem l vs && not (vfree_in l r) || mem r vs && not (vfree_in r l)
    | _ -> false in
  let rec top vs tm =
    match tm with
      Comb(Comb(Const("/\\",_),p),q) -> top vs p || top vs q
    | Comb(Comb(Const("=",_),p),q) when type_of p = bool_ty ->
        scan false vs p || scan true vs q || scan false vs q || scan true vs p
    | _ -> scan true vs tm in
  let rec views th =
    let tm = concl th in
    if is_conj tm then views (CONJUNCT1 th) @ views (CONJUNCT2 th)
    else if is_iff tm then let th1,th2 = EQ_IMP_RULE th in [th1; th2]
    else [th] in
  let rec unwind vs th =
    match (try Some(tryfind (fun l ->
                 let a,b = dest_eq(dest_neg l) in
                 if mem a vs && not (vfree_in a b) then a,b
                 else if mem b vs && not (vfree_in b a) then b,a
                 else fail()) (sat_disjuncts(concl th)))
           with Failure _ -> None) with
      Some(x,t) -> unwind (subtract vs [x]) (INST [t,x] th)
    | None -> vs,th in
  fun (gv:hol_type->term) vs th ->
    if not (top vs (concl th)) then [] else
    mapfilter (fun th ->
      let th1 = CONV_RULE pos th in
      let ys = map (gv o type_of) (fst(strip_forall(concl th1))) in
      let vs',th2 = unwind (vs @ ys) (SPECL ys th1) in
      if length vs' = length vs + length ys then fail() else
      let th3 = CONV_RULE (refl_conv THENC SMT_SIMP_CONV) th2 in
      if concl th3 = t_tm then fail() else
      GENL (filter (fun v -> vfree_in v (concl th3)) vs') th3) (views th);;

(* ------------------------------------------------------------------------- *)
(* Which types can get new terms as instances are made? An instance of a     *)
(* formula has a new term for each subterm containing a quantified variable, *)
(* and new witnesses for any quantifier inside it that needs them. So this   *)
(* notes the types of all such things, for a formula under a quantifier that *)
(* is to be instantiated; "sign" is 1 if the formula is to be true, -1 if    *)
(* false, and 0 if it could be either.                                       *)
(*                                                                           *)
(* For a variable of any other type the terms of the original problem are    *)
(* the only possible instances, and so it suffices to try them all.          *)
(* ------------------------------------------------------------------------- *)

let rec smt_growth st bvs sign tm =
  let grows ty =
    if not (mem ty st.growing) then st.growing <- ty::st.growing in
  match tm with
    Comb(Const("~",_),a) -> smt_growth st bvs (-sign) a
  | Comb(Comb(Const(("/\\" | "\\/"),_),a),b) ->
      smt_growth st bvs sign a; smt_growth st bvs sign b
  | Comb(Comb(Const("==>",_),a),b) ->
      smt_growth st bvs (-sign) a; smt_growth st bvs sign b
  | Comb(Const(("!" | "?") as q,_),Abs(x,b)) ->
      if (if q = "!" then sign <= 0 else sign >= 0) then grows(type_of x);
      smt_growth st (x::bvs) sign b
  | Abs(x,b) -> smt_growth st (x::bvs) 0 b
  | Comb(f,x) ->
      if exists (fun v -> vfree_in v tm) bvs then grows(type_of tm);
      smt_growth st bvs 0 f; smt_growth st bvs 0 x
  | _ -> ();;

(* ------------------------------------------------------------------------- *)
(* For a lemma with type variables: the ways of instantiating them that give *)
(* its constants types with which they occur in the problem (constants that  *)
(* do not occur say nothing; [[]] if nothing is learnt).                     *)
(* ------------------------------------------------------------------------- *)

let smt_tyseeds =
  let logical = ["/\\"; "\\/"; "==>"; "~"; "!"; "?"; "?!"; "COND"; "="; "@"] in
  fun st q ->
    itlist (fun c seeds ->
      let name,ty = dest_const c in
      let occs = Hashtbl.fold (fun tm _ acc ->
        match tm with
          Const(name',ty') when name' = name -> insert ty' acc
        | _ -> acc) st.leaves [] in
      let seeds' = setify (flat (map (fun tyin ->
        mapfilter (fun ty' -> type_match ty ty' tyin) occs) seeds)) in
      if seeds' = [] || length seeds' > 16 then seeds else seeds')
     (setify (find_terms (fun c ->
        is_const c && tyvars(type_of c) <> [] &&
        not (mem (fst(dest_const c)) logical)) (concl q.qthm))) [[]];;

(* ------------------------------------------------------------------------- *)
(* A formula seen as a conjunction of clauses, each a list of literals: an   *)
(* equivalence counts as two implications.                                   *)
(* ------------------------------------------------------------------------- *)

let rec smt_views tm =
  match tm with
    Comb(Comb(Const("/\\",_),p),q) -> smt_views p @ smt_views q
  | Comb(Comb(Const("=",_),p),q) when type_of p = bool_ty ->
      [sat_disjuncts(mk_imp(p,q)); sat_disjuncts(mk_imp(q,p))]
  | _ -> [sat_disjuncts tm];;

(* ------------------------------------------------------------------------- *)
(* Find instances of a quantified formula or lemma, calling "found" on each  *)
(* new one with its generation and the instantiated theorem. Variables whose *)
(* types cannot get new terms are given every term of that type in turn.     *)
(* The others are found by matching patterns against the terms in the table  *)
(* of generation below the current bound. The matching is modulo the current *)
(* congruence closure (given by the functions find and members): a subterm   *)
(* of the pattern may match any member of the class of the corresponding     *)
(* subterm. If there are no patterns such variables are instead given every  *)
(* term of their type.                                                       *)
(*                                                                           *)
(* The function "truth" gives the value of a formula in the assignment (1    *)
(* true, -1 false, 0 not settled). An instance that is already true is not   *)
(* produced, since it would change nothing (it is found again in a later     *)
(* round if it is no longer true then), and a partial match is given up as   *)
(* soon as it makes true one literal of the formula seen as a clause.        *)
(*                                                                           *)
(* If "exhaust" is set, for the last resort, the patterns are instead the    *)
(* hypotheses of that clause, and the variables they leave are given the     *)
(* terms of the original problem; this is done only for the formulas of the  *)
(* problem and the theorems given to SMT (qenum), also when the latter have  *)
(* type variables, which are then instantiated to fit the terms, starting    *)
(* from the types at which their constants occur. There a variable that a    *)
(* hypothesis equates to a term is given that term, a variable of a function *)
(* type may also be given a function that is applied in the problem, and a   *)
(* variable with no candidate at all gets a term made up for the purpose.    *)
(* A variable that the formula uses only as a function may then be given     *)
(* the body of a quantified formula of the original problem as well: so P in *)
(* an induction scheme gets (\n. Q[n]) where (!n. Q[n]) is to be proved.     *)
(* ------------------------------------------------------------------------- *)

let smt_instances =
  let t = `T` and f = `F`
  and logical = ["/\\"; "\\/"; "==>"; "~"; "!"; "?"; "?!"; "COND"] in
  fun st ((find:int->int),members) truth exhaust owner q found ->
    let fixed v =
      let ty = type_of v in ty = bool_ty || not (mem ty st.growing) in
    (* In the last resort only terms of the original problem are tried, one
       for each class *)
    let first i =
      st.tgen.(i) = 0 &&
      forall (fun j -> st.tgen.(j) > 0 || j >= i) (members i) in
    (* For a variable of a function type the functions applied in the
       problem are candidates in the last resort, though they are not terms
       of it in their own right: with the type instantiations that fit *)
    let operators ty tyin =
      match ty with
        Tyapp("fun",_) ->
          Hashtbl.fold (fun tm k acc ->
            if st.tused.(k) || st.tgen.(k) > 0 then acc else
            match tm with
              Const(c,_) when mem c logical || c = "=" || c = "@" ||
                              mem c (!smt_interpreted) -> acc
            | Const(_,ty') | Var(_,ty') ->
                if q.qpoly then
                  (match (try Some(type_match ty ty' tyin)
                          with Failure _ -> None) with
                     Some tyin' -> (k,tyin')::acc
                   | None -> acc)
                else if ty' = ty then (k,tyin)::acc else acc
            | _ -> acc) st.leaves []
      | _ -> [] in
    (* The bodies of the quantified formulas of the original problem, by
       type: for a variable used only as a function, in the last resort *)
    let bodies v =
      if exhaust && mem v q.qfuns then
        Hashtbl.fold (fun ty l acc ->
          (ty,filter (fun i -> st.tgen.(i) = 0) (!l)) :: acc) st.binders []
      else [] in
    let all_of v =
      let ty = type_of v in
      if ty = bool_ty then [smt_tid st t; smt_tid st f] else
      let l = try !(Hashtbl.find st.bytype ty) with Not_found -> [] in
      let ops =
        (if fixed v || exhaust then map fst (operators ty []) else []) @
        (try assoc ty (bodies v) with Failure _ -> []) in
      (* A type is not empty: if there is no term of it, make one up, unless
         instances may be found by matching and bring terms with them *)
      if l = [] && ops = [] && (fixed v || exhaust)
      then [smt_tid st (smt_genvar st ty)] else
      if fixed v then l @ ops else
      if exhaust then
        let l' = filter first l @ ops in
        if l' = [] then [smt_tid st (smt_genvar st ty)] else l' else
      filter (fun i -> st.tgen.(i) < st.depth ||
                       (st.postponed <- true; false)) l in
    (* The terms that a variable may be given, each with the instantiation
       of types: for a lemma with type variables, any term of a type that
       is an instance of the variable's *)
    let candidates v tyin =
      if not q.qpoly then map (fun i -> i,tyin) (all_of v) else
      let ty = type_of v in
      let l = sort (fun (i,_) (j,_) -> st.tgen.(i) <= st.tgen.(j))
       (Hashtbl.fold (fun ty' l acc ->
          match (try Some(type_match ty ty' tyin) with Failure _ -> None) with
            Some tyin' ->
              itlist (fun i acc -> if first i then (i,tyin')::acc else acc)
                     (!l) acc
          | None -> acc) st.bytype []) @ operators ty tyin @
       flat (map (fun (ty',l) ->
         match (try Some(type_match ty ty' tyin) with Failure _ -> None) with
           Some tyin' -> map (fun i -> i,tyin') l
         | None -> []) (bodies v)) in
      (* If there is none, but the type is settled, make a term up *)
      if l <> [] ||
         exists (fun tv -> not (exists (fun (_,tv') -> tv' = tv) tyin))
                (tyvars ty)
      then l else [smt_tid st (smt_genvar st (type_subst tyin ty)),tyin] in
    (* Variables of types with finitely many terms are given all of them,
       except those in hypotheses usable as patterns, which are matched.
       The rest of the plan depends only on the formula and on which
       variables those are, and is kept from one round to the next *)
    let fixedvs = if q.qpoly then [] else filter fixed q.qvars in
    let lits,hfix,triggers =
      try let fvs,plan = Hashtbl.find st.plans (owner,exhaust) in
          if fvs = fixedvs then plan else raise Not_found
      with Not_found ->
      (* The literals of the formula seen as a clause, with their variables *)
      let lits = map (fun l -> l,filter (fun v -> vfree_in v l) q.qvars)
                     (sat_disjuncts (concl q.qthm)) in
      (* Its hypotheses, i.e. its negated atoms with variables: those usable
         as patterns (see smt_triggers), and equations between terms. An
         instance fails in the model only if its hypotheses are true there,
         and for the first kind that means they match terms that exist (or
         it is likely enough), so matching finds what is needed *)
      let negs = mapfilter (fun (l,vs) ->
        if vs = [] then fail() else dest_neg l) lits in
      let usable a =
        mem a q.qpats &&
        (match fst(strip_comb a) with
           Const(c,_) -> not (mem c logical || c = "=" ||
                              not q.qenum && mem c (!smt_interpreted))
         | _ -> true)
      and equation a = is_eq a && type_of(rand a) <> bool_ty in
      let hyps = filter usable negs and eqs = filter equation negs in
      let hfix =
        filter (fun a -> exists (fun v -> vfree_in v a) fixedvs) hyps in
      let need = subtract q.qvars fixedvs in
      let triggers =
        if exhaust then
          (* In the last resort match all the hypotheses, with terms of any
             generation, and also try all the terms of the original problem
             for the variables (as many as the budget allows) *)
          if not q.qenum then [] else
          mapfilter (fun view ->
            let negs = mapfilter (fun l ->
              if exists (fun v -> vfree_in v l) q.qvars then dest_neg l
              else fail()) view in
            let hs = filter (fun a -> mem a hyps || mem a eqs ||
                                      usable a || equation a) negs in
            if hs = [] then fail() else hs) (smt_views (concl q.qthm)) @ [[]]
        else
          map (fun ps -> hfix @ ps)
           (if need = [] && not q.qpoly then [[]] else
            let ts = smt_triggers (not q.qenum) q.qpats need in
            if ts = [] && not q.qpoly then [[]] else ts) in
      Hashtbl.replace st.plans (owner,exhaust) (fixedvs,(lits,hfix,triggers));
      lits,hfix,triggers in
    let budget = ref 1000 in
    let tyvs = lazy(type_vars_in_term (concl q.qthm)) in
    let finish (env,tyin) gens =
      (* An instance is known by the terms and the types put in *)
      let tyin' = setify (filter (fun (ty,ty') -> ty <> ty') tyin) in
      let key = owner,map (fun v -> try assoc v env with Failure _ -> -1)
                          q.qvars,tyin' in
      decr budget;
      if not (Hashtbl.mem st.insts key) then
        (* Not an instance at a type that is foreign to the problem: one of
           the formula's type variables left as it is, when no term has it *)
        if tyin' = [] && not q.qpoly ||
           q.qpoly &&
           (let tvs = subtract (Lazy.force tyvs) (map snd tyin) in
            tvs = [] ||
            subset tvs (Hashtbl.fold (fun ty _ -> union (tyvars ty))
                                     st.bytype []))
        then
          let sub = map (fun (v,i) -> st.tterm.(i),inst tyin' v) env in
          (* An instance that holds in the model already is of no use now *)
          if truth (vsubst sub (inst tyin' (concl q.qthm))) <> 1 then
           (Hashtbl.add st.insts key ();
            let th = INSTANTIATE ([],sub,tyin') q.qthm in
            (* The formulas instantiated are already simplified, so an
               instance needs simplifying only around terms put in that
               could give something to do *)
            let tms = filter (not o smt_inert) (map fst sub) in
            found (itlist max gens 0)
                  (if tms = [] then th else
                   let th' = CONV_RULE (SMT_SIMP_AT_CONV tms) th in
                   (* The values that evaluation has produced are not to be
                      put for variables in their turn *)
                   List.iter (fun v -> Hashtbl.replace st.computed v ())
                    (subtract (find_terms smt_value (concl th'))
                              (find_terms smt_value (concl th)));
                   th')) in
    (* A partial instance in which one of the literals is already true in the
       model cannot lead to an instance that fails there, and is given up *)
    let dead (env,tyin) =
      let tyin' = filter (fun (ty,ty') -> ty <> ty') tyin in
      (tyin' = [] || q.qpoly) &&
      (let sub = map (fun (v,i) -> st.tterm.(i),inst tyin' v) env in
       exists (fun (l,vs) ->
         forall (fun v -> can (assoc v) env) vs &&
         truth (vsubst sub (inst tyin' l)) = 1) lits) in
    (* Give values to the variables vs in all ways *)
    let rec enumerate vs ((env,tyin) as e) gens =
      match vs with
        [] -> finish e gens
      | v::rest ->
          List.iter (fun (i,tyin') ->
            if not exhaust || !budget > 0 then
              let e' = (v,i)::env,tyin' in
              if rest = [] && not exhaust || not (dead e') then
                let g = st.tgen.(i) in
                enumerate rest e'
                 ((if fixed v && not q.qpoly && not (exhaust && mem v q.qfuns)
                   then g else g + 1)::gens))
           (candidates v tyin) in
    (* Match pattern against term number i, modulo congruence. A variable
       is given the oldest term of the class, so that instances that are
       the same modulo congruence coincide: but not a truth value or a
       numeral, which could be simplified away with what is said about the
       term. Of the combinations in a class, those with the same classes
       of function and argument match in the same ways, so one of them is
       enough *)
    let rec ematch pat i ((env,tyin) as e) k =
      match pat with
        Var(_,ty) when mem pat q.qvars ->
          (try if find(assoc pat env) = find i then k e with Failure _ ->
           match (try Some(type_match ty (type_of st.tterm.(i)) tyin)
                  with Failure _ -> None) with
             Some tyin' ->
               let i' = try List.find (fun j ->
                              let tm = st.tterm.(j) in
                              not (smt_value tm))
                             (members i)
                        with Not_found -> i in
               k ((pat,i')::env,tyin')
           | None -> ())
      | Comb(pf,px)
        when (match pf with Const("NUMERAL",_) -> false | _ -> true) ->
          let seen = ref [] in
          List.iter (fun j ->
            let j1 = st.trator.(j) in
            if j1 >= 0 then
              let key = find j1,find st.trand.(j) in
              if not (mem key (!seen)) then
                (seen := key :: !seen; ematch_comb pat j e k)) (members i)
      | Const(c,ty) when q.qpoly ->
          List.iter (fun j ->
            match st.tterm.(j) with
              Const(c',ty') when c' = c ->
                (match (try Some(type_match ty ty' tyin)
                        with Failure _ -> None) with
                   Some tyin' -> k (env,tyin')
                 | None -> ())
            | _ -> ()) (members i)
      | _ ->
          (match (try Some(smt_tid_old st pat) with Not_found -> None) with
             Some j -> if find j = find i then k e
           | None -> ())
    (* Match a combination against the combination with number j itself,
       trying the arguments of a commutative operator both ways round *)
    and ematch_comb pat j e k =
      let j1 = st.trator.(j) in
      if j1 >= 0 then
        match pat with
          Comb(Comb(Const(c,_) as op,pa),pb)
          when mem c (!smt_commutative) && st.trator.(j1) >= 0 ->
            let x = st.trand.(j1) and y = st.trand.(j) in
            ematch op st.trator.(j1) e (fun e' ->
              ematch pa x e' (fun e'' -> ematch pb y e'' k);
              ematch pa y e' (fun e'' -> ematch pb x e'' k))
        | _ -> ematch (rator pat) j1 e
                      (fun e' -> ematch (rand pat) st.trand.(j) e' k) in
    (* Match the patterns in turn, then deal with any variables left *)
    let rec matching pats ((env,_) as e) gens =
      let vs = if pats <> [] || q.qpoly && not exhaust then []
               else filter (fun v -> not (can (assoc v) env)) q.qvars in
      (* A complete instance is checked against the model when it turns out
         to be new, so not here as well (but in the last resort those that
         fail the check do not count against the budget) *)
      if pats = [] && vs = [] && not exhaust then finish e gens else
      if dead e then () else
      match pats with
        [] -> enumerate vs e gens
      | p::rest when exhaust && is_eq p ->
          (* A negated equation among the hypotheses: only an instance that
             makes the two sides equal fails in the model, so match one
             side, then the other with a term in the same class *)
          let next i e' =
            matching rest e' ((st.tgen.(i) + 1)::gens) in
          let side a b =
            let avs = filter (fun v -> vfree_in v a) q.qvars in
            if avs = [] then
              (try let i = smt_tid_old st a in ematch b i e (next i)
               with Not_found -> ())
            else if forall (fun v -> can (assoc v) env) avs &&
                    mem b q.qvars && not (can (assoc b) env) then
              (* The other side is a variable: give it this very term *)
              let tyin' = filter (fun (ty,ty') -> ty <> ty') (snd e) in
              let sub = map (fun (v,i) -> st.tterm.(i),inst tyin' v) env in
              let tm = vsubst sub (inst tyin' a) in
              let g = st.gen in
              st.gen <- 1;
              let i = smt_tid st tm in
              st.gen <- g;
              ematch b i e (next i)
            else if is_comb a then
              match fst(strip_comb a) with
                (Const(name,_) | Var(name,_)) as h when not (mem h q.qvars) ->
                  List.iter (fun i ->
                    if st.tgen.(i) < !smt_depth then
                      ematch_comb a i e (fun e' -> ematch b i e' (next i)))
                   (try !(Hashtbl.find st.byhead name) with Not_found -> [])
              | _ -> () in
          side (lhand p) (rand p); side (rand p) (lhand p)
      | p::rest ->
          let h = fst(strip_comb p) in
          let h' = try fst(strip_comb st.tterm.(assoc h env))
                   with Failure _ -> h in
          let name = match h' with Const(s,_) | Var(s,_) -> s | _ -> "" in
          let fx = mem p hfix in
          List.iter (fun i ->
            let g = st.tgen.(i) in
            if not fx && not exhaust && g >= st.depth
            then st.postponed <- true else
            if g < !smt_depth then
              ematch_comb p i e (fun e' ->
                matching rest e' ((if fx then g else g + 1)::gens)))
           (try !(Hashtbl.find st.byhead name) with Not_found -> []) in
    let vs = filter (fun v -> not (exists (vfree_in v) hfix)) fixedvs in
    let rec start vs ((env,tyin) as e) gens =
      match vs with
        [] -> List.iter (fun ps -> matching ps e gens) triggers
      | v::rest ->
          List.iter (fun i -> start rest ((v,i)::env,tyin) (st.tgen.(i)::gens))
                    (all_of v) in
    let tyseeds = if exhaust && q.qpoly then smt_tyseeds st q else [[]] in
    List.iter (fun tyin -> start vs ([],tyin) [])
              (if tyseeds = [[]] then tyseeds else tyseeds @ [[]]);;

(* ------------------------------------------------------------------------- *)
(* The last resort of all, when even that finds nothing: instances as in     *)
(* resolution. Where a positive literal of one quantified formula and a      *)
(* negative literal of another (both seen as clauses, and "active" lists the *)
(* formulas with their owners) are atoms that can be unified, both formulas  *)
(* are instantiated accordingly, with an arbitrary term for any variable     *)
(* left over. Unlike matching, this can give instances with terms that have  *)
(* not arisen: from P(f x) and ~P y, the instance of the latter with f a.    *)
(* ------------------------------------------------------------------------- *)

let smt_unify =
  let logical = ["/\\"; "\\/"; "==>"; "~"; "!"; "?"; "?!"; "COND"; "="] in
  fun st truth active add ->
    let atoms q =
      mapfilter (fun l ->
        let pos = not (is_neg l) in
        let a = if pos then l else dest_neg l in
        if not (mem a q.qpats) then fail() else
        match fst(strip_comb a) with
          Const(c,_) when not (mem c logical || mem c (!smt_interpreted)) ->
            pos,a
        | Var(_,_) as h when not (mem h q.qvars) -> pos,a
        | _ -> fail())
       (flat (smt_views (concl q.qthm))) in
    (* A variable that a hypothesis equates to a term is best given it *)
    let equated q =
      mapfilter (fun l ->
        let x,t = dest_eq(dest_neg l) in
        if mem x q.qvars && not (vfree_in x t) then x,t
        else if mem t q.qvars && not (vfree_in t x) then t,x
        else fail())
       (flat (smt_views (concl q.qthm))) in
    (* An arbitrary term of a type: the first of the original problem, or
       one made up (and kept as such a term) *)
    let arbs = ref [] in
    let arb ty =
      try assoc ty (!arbs) with Failure _ ->
      let l = filter (fun i -> st.tgen.(i) = 0)
                     (try !(Hashtbl.find st.bytype ty) with Not_found -> []) in
      let tm = if l = [] then
                 (let v = smt_genvar st ty in ignore(smt_tid st v); v)
               else st.tterm.(last l) in
      arbs := (ty,tm) :: !arbs; tm in
    (* Terms made here are not terms of the original problem *)
    let tid tm =
      let g = st.gen in
      st.gen <- 1;
      let i = smt_tid st tm in
      st.gen <- g; i in
    let count = ref 0 in
    let instance (owner,q,fix) tyin vs tms =
      let ids = map tid tms in
      let key = owner,ids,setify tyin in
      if not (Hashtbl.mem st.insts key) && !count < 300 then
        let sub = zip tms vs in
        if truth (vsubst sub (inst tyin (concl q.qthm))) <> 1 then
         (Hashtbl.add st.insts key ();
          incr count;
          add fix (1 + itlist (fun i m -> max st.tgen.(i) m) ids 0)
              (CONV_RULE SMT_SIMP_CONV (INSTANTIATE ([],sub,tyin) q.qthm))) in
    (* Each formula with its variables, usable atoms and equated variables;
       one with type variables in each way that fits the problem *)
    let cls = flat (map (fun ((_,q,_) as c) ->
      let ats = atoms q and eqd = equated q in
      mapfilter (fun tyin ->
        if not (subset (type_vars_in_term (concl q.qthm)) (map snd tyin))
        then fail() else
        let tyin' = filter (fun (x,y) -> x <> y) tyin in
        c,tyin',map (inst tyin') q.qvars,
        map (fun (p,a) -> p,inst tyin' a) ats,
        map (fun (x,t) -> inst tyin' x,inst tyin' t) eqd)
       (if q.qpoly then smt_tyseeds st q else [[]])) active) in
    List.iter (fun (c1,ty1,vs1,as1,eq1) ->
      List.iter (fun (c2,ty2,vs2,as2,eq2) ->
        List.iter (fun (p1,a1) ->
          if p1 then
            List.iter (fun (p2,a2) ->
              if not p2 && not (c1 == c2 && a1 = a2) then
                try let vs2' = map (smt_genvar st o type_of) vs2 in
                    let ren = zip vs2' vs2 in
                    let _,ins,_ = term_unify (vs1 @ vs2') a1 (vsubst ren a2) in
                    let eqd =
                      eq1 @ map (fun (x,t) -> vsubst ren x,vsubst ren t) eq2 in
                    let rec fill n tm =
                      let tm' = vsubst ins tm in
                      vsubst (map (fun u ->
                        (if n > 0 && can (assoc u) eqd
                         then fill (n - 1) (assoc u eqd)
                         else arb(type_of u)),u)
                       (intersect (frees tm') (vs1 @ vs2'))) tm' in
                    instance c1 ty1 vs1 (map (fill 3) vs1);
                    instance c2 ty2 vs2 (map (fill 3) vs2')
                with Failure _ -> ()) as2) as1) cls) cls;;

(* ------------------------------------------------------------------------- *)
(* Deal with the quantified formulas among the relevant atoms, and with the  *)
(* general lemmas, returning what is to be asserted as a list of items       *)
(* (generation,literal hypotheses,whether to fix them,theorem).              *)
(* ------------------------------------------------------------------------- *)

let smt_quantifiers =
  let neg_tm = `(~)` in
  fun st cc truth exhaust atoms ->
  let s = st.sat in
  let results = ref [] in
  let count = ref st.nlemmas in
  let add fix g th =
    incr count;
    if !count > st.limit then failwith "too many instances" else
    results := (g,hyp th,fix,th) :: !results in
  let active = ref [] in
  let instances owner q fix =
    if exhaust && q.qenum then active := (owner,q,fix) :: !active;
    smt_instances st cc truth exhaust owner q (add fix) in
  List.iter (fun (v,b) ->
    let tm = s.vterm.(v) in
    if is_forall tm || is_exists tm then
      if is_forall tm = b then
        let q = try Hashtbl.find st.quants v with Not_found ->
                let vs,th = SMT_BODY (smt_genvar st)
                                     (if b then tm else mk_neg tm) in
                (* What the one-point rule gives is asserted as a formula
                   in its own right *)
                List.iter (fun th' ->
                  results := (st.tgen.(smt_tid st tm),hyp th',true,th') ::
                             !results)
                 (SMT_UNWIND (smt_genvar st) vs th);
                let th = CONV_RULE SMT_SIMP_CONV th in
                let q = smt_quant false th vs in
                (* Skolem functions for the witnesses that instances will
                   need, which count as terms of the problem *)
                let rules,sks = SMT_SKOLEM (smt_genvar st) vs th in
                List.iter (fun (k,r) -> Hashtbl.add st.rules k r) rules;
                st.skolems <- sks @ st.skolems;
                List.iter (fun (f,_) -> ignore(smt_rator_tid st f)) sks;
                smt_growth st [] (if b then 1 else -1) tm;
                Hashtbl.add st.quants v q; q in
        instances v q true
      else if not (Hashtbl.mem st.insts (v,[],[])) then
       (Hashtbl.add st.insts (v,[],[]) ();
        (* The witness: by a Skolem function if the formula is an instance
           of the left-hand side of a rule, and otherwise a new variable *)
        let g,fix,th =
          try tryfind (fun (xs,eq) ->
                let pat = lhand(concl eq) in
                let _,_,tyin as i =
                  term_match (subtract (frees pat) xs) pat tm in
                if exists (fun (ty,ty') -> ty <> ty') tyin then fail() else
                let eq' = INSTANTIATE i eq in
                if is_exists tm then tm,true,EQ_MP eq' (ASSUME tm) else
                let g = mk_neg tm in
                g,true,EQ_MP (AP_TERM neg_tm eq') (ASSUME g))
               (Hashtbl.find_all st.rules (smt_rule_key [] tm) @
                Hashtbl.find_all st.rules "")
          with Failure _ ->
            let w,(g,th) = SMT_WITNESS (smt_genvar st) tm in
            st.skolems <- w::st.skolems;
            if can dest_fun_ty (type_of(fst w))
            then ignore(smt_rator_tid st (fst w));
            g,false,th in
        results := (st.tgen.(smt_tid st tm),[g],fix,th) :: !results))
   atoms;
  let n = ref 0 in
  List.iter (fun q -> decr n; instances (!n) q false) st.lemmas;
  if exhaust && !results = [] then smt_unify st truth (rev(!active)) add;
  !results;;

(* ------------------------------------------------------------------------- *)
(* Lemmas that are always available. These are used by matching patterns in  *)
(* them against the terms that arise (never by trying every term), and their *)
(* type variables may be instantiated too. So e.g. |- !x y. FST(x,y) = x is  *)
(* instantiated for each pair (x,y) that turns up. This is a simple way of   *)
(* supporting a theory when a few such instances are all that is needed.     *)
(* What the one-point rule gives for a lemma is used as a further lemma.     *)
(* ------------------------------------------------------------------------- *)

let smt_lemma_quants (gv:hol_type->term) th =
  let rec split th =
    let th' = SPEC_ALL th in
    if is_conj(concl th') then flat(map split (CONJUNCTS th'))
    else [th'] in
  let quant th =
    let th' = GEN_ALL th in
    let vs = map (gv o type_of) (fst(strip_forall(concl th'))) in
    smt_quant true (CONV_RULE SMT_SIMP_CONV (SPECL vs th')) vs in
  flat (map (fun th ->
    let q = quant th in
    q :: filter (fun q' -> q'.qvars <> [])
                (map quant (SMT_UNWIND gv q.qvars q.qthm))) (split th));;

(* ------------------------------------------------------------------------- *)
(* The lemmas, and the index beyond those of all their variables: the        *)
(* variables put for the quantified variables of each lemma are numbered on  *)
(* from those of the lemmas before, and apart from any in the lemma itself.  *)
(* ------------------------------------------------------------------------- *)

let smt_lemmas = ref([]:smt_quant list);;

let smt_lemma_index = ref 1;;

let extend_smt_lemmas ths =
  List.iter (fun th ->
    let next = ref(max (!smt_lemma_index) (genvar_index [concl th])) in
    let gv ty = let n = !next in next := n + 1; mk_genvar(n,ty) in
    smt_lemmas := (!smt_lemmas) @ smt_lemma_quants gv th;
    smt_lemma_index := !next) ths;;

(* ------------------------------------------------------------------------- *)
(* Theory solvers. A solver is given a function mapping a term to a          *)
(* representative of its class under congruence closure, and the literals    *)
(* that currently hold. It returns theorems of the form A |- p where each    *)
(* hypothesis in A is one of those literals or an equation between terms     *)
(* with the same representative: a refutation A |- F, or something else it   *)
(* wants taken into account, e.g. a case split |- x = y \/ x < y \/ y < x.   *)
(* It should return nothing if the literals look consistent to it. If it     *)
(* fails, it is taken to have given up on these literals: the search goes    *)
(* on, but should nothing else refute them, SMT fails saying so.             *)
(* ------------------------------------------------------------------------- *)

let smt_theories =
  ref([]:(string * ((term->term) -> term list -> thm list)) list);;

(* ------------------------------------------------------------------------- *)
(* The check made on each full assignment. The relevant atoms are closed     *)
(* under congruence; unless that gives a contradiction, each theory solver   *)
(* in turn is tried until one produces a clause not already present. If none *)
(* does, quantified formulas are instantiated, raising the bound on the      *)
(* generations of terms used (up to smt_depth) if that gives nothing, and    *)
(* as a last resort trying all the terms of the original problem.            *)
(* ------------------------------------------------------------------------- *)

let smt_timings = Multicore.Local.make (fun () -> ref([]:(string * float) list));;

let smt_time name f x =
  if not (!smt_verbose) then f x else
  let t0 = Sys.time() in
  let finish() =
    let smt_times = Multicore.Local.get smt_timings in
    let t = Sys.time() -. t0 in
    let t' = try assoc name (!smt_times) with Failure _ -> 0.0 in
    smt_times := (name,t +. t') ::
                 filter (fun (n,_) -> n <> name) (!smt_times) in
  try let y = f x in finish(); y with e -> finish(); raise e;;

let smt_final st () =
  let s = st.sat in
  st.nchecks <- st.nchecks + 1;
  let vars = smt_time "relevancy" smt_relevant st in
  let atoms = filter (fun (v,_) -> st.vkind.(v) = 0) vars in
  let lits = map (fun (v,b) ->
    if b then s.vterm.(v) else mk_neg s.vterm.(v)) atoms in
  let rep,prove_eq,contr,open_bools,cc =
    smt_time "congruence" (smt_cc st) vars in
  let discharge th =
    itlist (fun h th ->
      if mem h lits || not (is_eq h) then th else
      try PROVE_HYP (prove_eq (lhand h) (rand h)) th
      with Failure _ -> th) (hyp th) th in
  let gaveup = ref "" in
  let theory (name,solver) =
    let ths = try smt_time name (solver rep) lits
              with Failure msg -> gaveup := name ^ ": " ^ msg; [] in
    let ths = filter (smt_isnew st) (map discharge ths) in
    if ths = [] then fail() else map (fun th -> 0,hyp th,true,th) ths in
  (* The value of a formula in the assignment: 1 if true, -1 if false and 0
     if not settled by the relevant atoms and the equalities among terms *)
  let rel = Hashtbl.create 100 in
  List.iter (fun (v,b) -> Hashtbl.replace rel v b) vars;
  let find = fst cc in
  let rec truth tm =
    match tm with
      Const("T",_) -> 1
    | Const("F",_) -> -1
    | Comb(Const("~",_),p) -> - truth p
    | Comb(Comb(Const("/\\",_),p),q) -> min (truth p) (truth q)
    | Comb(Comb(Const("\\/",_),p),q) -> max (truth p) (truth q)
    | Comb(Comb(Const("==>",_),p),q) -> max (- truth p) (truth q)
    | Comb(Comb(Const("=",_),p),q) when type_of p = bool_ty ->
        let a = truth p and b = truth q in
        if a = 0 || b = 0 then atom tm else if a = b then 1 else -1
    | _ -> atom tm
  and atom tm =
    match (try Hashtbl.find_opt rel (smt_lit_old st tm lsr 1)
           with Not_found -> None) with
      Some b -> if b = (smt_lit_old st tm land 1 = 0) then 1 else -1
    | None ->
        match tm with
          Comb(Comb(Const("=",_),l),r) ->
            (try if find(smt_tid_old st l) = find(smt_tid_old st r) then 1
                 else 0
             with Not_found -> 0)
        | _ -> 0 in
  let rec quantifiers() =
    st.postponed <- false;
    let l = smt_time "quantifiers" (smt_quantifiers st cc truth false) atoms in
    if l <> [] then l
    else if st.postponed && st.depth < !smt_depth
    then (st.depth <- st.depth + 1; quantifiers())
    else let l = smt_time "enumeration" (smt_quantifiers st cc truth true)
                          atoms in
         if l <> [] then l else fail() in
  (* A Boolean argument with no value is made relevant, once; if that does
     not give it a value, carry on without one *)
  let open_new = subtract open_bools st.opened in
  try let l = if contr <> [] then map (fun th -> 0,hyp th,true,th) contr
              else if open_new <> [] then [] else
              try tryfind theory (!smt_theories)
              with Failure _ -> quantifiers() in
      (* The limit is on the clauses from all these sources together (the
         instances are also counted while they are made, in smt_quantifiers,
         so that no more are made than can be used) *)
      if st.nlemmas + length l > st.limit then failwith "too many instances";
      sat_backtrack s 0;
      List.iter (fun tm -> st.forced <- smt_lit st tm :: st.forced;
                           st.opened <- tm :: st.opened) open_new;
      List.iter (fun (g,gs,fix,th) ->
        if !smt_trace then (print_thm th; print_newline());
        st.gen <- g; smt_assert st gs fix th) (rev l);
      st.gen <- 0;
      st.nlemmas <- st.nlemmas + length l;
      true
  with Failure msg ->
    if msg = "too many instances" then failwith msg else
    if !gaveup <> "" then failwith("gave up (" ^ !gaveup ^ ")") else
    if !smt_trace then
     (Format.print_string("SMT: no more to do (" ^ msg ^ "); literals:");
      Format.print_newline();
      List.iter (fun tm -> print_term tm; Format.print_newline()) lits);
    false;;

(* ------------------------------------------------------------------------- *)
(* The main rule, with a given limit on the clauses that may be added during *)
(* the search (instances of quantified formulas and of lemmas, and what the  *)
(* theory solvers return); SMT is this with the limit smt_max_instances. A   *)
(* small limit gives an attempt that either succeeds soon or gives up.       *)
(* ------------------------------------------------------------------------- *)

let SMT_PRESIMP_CONV =
  let is_term_cond tm = is_cond tm && type_of tm <> bool_ty in
  let rec conds tm =
    match tm with
      Comb(Const("~",_),_) -> RAND_CONV conds tm
    | Comb(Comb(Const(("/\\" | "\\/" | "==>"),_),_),_) -> BINOP_CONV conds tm
    | Comb(Comb(Const("=",_),l),_) when type_of l = bool_ty ->
        BINOP_CONV conds tm
    | Comb(Const(("!" | "?"),_),Abs(_,_)) -> BINDER_CONV conds tm
    | _ -> if is_cond tm && not (is_term_cond tm)
           then COMB2_CONV (BINOP_CONV conds) conds tm
           else if can (find_term is_term_cond) tm then
             let th = CONDS_ELIM_CONV tm in
             let tm' = rand(concl th) in
             if tm' = tm then th else TRANS th (conds tm')
           else REFL tm in
  fun tm ->
    let th = SMT_SIMP_CONV tm in
    let tm' = rand(concl th) in
    if can (find_term is_term_cond) tm' then TRANS th (conds tm') else th;;

let GEN_SMT =
  let t_tm = `T` in
  fun limit ths tm ->
    let st = smt_create limit in
    st.lemmas <- !smt_lemmas;
    st.fresh <- itlist (fun th n -> max n (genvar_index(concl th::hyp th)))
                       ths (max (!smt_lemma_index) (genvar_index [tm]));
    List.iter (fun th ->
      let th' = CONV_RULE SMT_PRESIMP_CONV (GEN_ALL th) in
      (* A fact such as |- inv(&1) = &1 that evaluates to T is kept as it
         is, for the sake of the terms in it *)
      let th' = if concl th' = t_tm && not (can (find_term is_abs) (concl th))
                then th else th' in
      if type_vars_in_term (concl th') = [] || hyp th' <> []
      then smt_assert st [] false th'
      else st.lemmas <- map (fun q -> {q with qenum = true})
                            (smt_lemma_quants (smt_genvar st) th') @
                          st.lemmas) ths;
    smt_assert st [] false (CONV_RULE SMT_PRESIMP_CONV (ASSUME(mk_neg tm)));
    let s = st.sat in
    let smt_times = Multicore.Local.get smt_timings in
    let report() =
      if !smt_verbose then
       (Format.print_string
         (Printf.sprintf
           "SMT: %d variables, %d clauses, %d decisions, %d conflicts, \
            %d checks, %d lemmas, %d terms\n"
           s.nvars s.nclauses s.ndecisions s.nconflicts
           st.nchecks st.nlemmas st.nterms);
        List.iter (fun (n,t) ->
          Format.print_string(Printf.sprintf "  %s %.3f" n t))
         (rev(!smt_times));
        Format.print_newline()) in
    smt_times := []; Multicore.Local.get smt_branch_count := 0;
    let k = try smt_time "search" (sat_solve s) (smt_final st)
            with Failure msg ->
                   report();
                   failwith(if msg = "satisfiable" then "SMT: no proof found"
                            else "SMT: " ^ msg)
               | e -> report(); raise e in
    let th = CCONTR tm (rev_itlist CHOOSE st.skolems
                         (smt_time "proof" (sat_prove s) k)) in
    report();
    if subset (hyp th) (unions(map hyp ths)) then th
    else failwith "SMT: unexpected hypotheses in result";;

let SMT ths tm = GEN_SMT (!smt_max_instances) ths tm;;

(* ------------------------------------------------------------------------- *)
(* Functions given by abstractions, which are otherwise just atomic terms:   *)
(* a true equation f = (\x. t[x]) yields !x. f x = t[x], and a false one     *)
(* ?x. ~(f x = t[x]).                                                        *)
(* ------------------------------------------------------------------------- *)

let SMT_FUNCTIONS =
  let pth = prove
   (`!f g:A->B. ~(f = g) ==> ?x. ~(f x = g x)`,
    REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM]) in
  fun (rep:term->term) lits ->
    mapfilter (fun lit ->
      let l,r = dest_eq(if is_neg lit then rand lit else lit) in
      if not (is_abs l || is_abs r) then fail() else
      CONV_RULE SMT_SIMP_CONV
       (if is_neg lit then MP (ISPECL [l;r] pth) (ASSUME lit)
        else EQ_MP (ISPECL [l;r] FUN_EQ_THM) (ASSUME lit))) lits;;

smt_theories := (!smt_theories) @ ["functions",SMT_FUNCTIONS];;

(* ------------------------------------------------------------------------- *)
(* The first lemmas to be instantiated by matching: for conditionals, and    *)
(* the property of a term (@x. P[x]).                                        *)
(* ------------------------------------------------------------------------- *)

extend_smt_lemmas
 [prove(`!b (x:A) y. (b ==> (if b then x else y) = x) /\
                     (~b ==> (if b then x else y) = y)`,
        REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[]);
  prove(`!P:A->bool. (?x. P x) ==> P((@) P)`,MESON_TAC[SELECT_AX])];;

(* ------------------------------------------------------------------------- *)
(* Tactics.                                                                  *)
(* ------------------------------------------------------------------------- *)

let SMT_TAC ths (asl,w) = ACCEPT_TAC (SMT ths w) (asl,w);;

let ASM_SMT_TAC ths (asl,w) = ACCEPT_TAC (SMT (map snd asl @ ths) w) (asl,w);;
