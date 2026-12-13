(* ========================================================================= *)
(* A SAT solver as a derived rule.                                           *)
(*                                                                           *)
(*      SAT_RULE : term -> thm                                               *)
(*      SAT_TAC, ASM_SAT_TAC : tactic                                        *)
(*                                                                           *)
(* SAT_RULE proves a formula that is a propositional tautology when its      *)
(* subformulas not built by the propositional connectives (and conditionals  *)
(* between formulas) are taken as atoms, like TAUT but by the method of      *)
(* modern SAT solvers, which copes with much larger problems. The formula is *)
(* negated and put into clauses, a search is made for an assignment of truth *)
(* values to the atoms that satisfies them, and when it has shown that there *)
(* is none, the steps of resolution that show it are replayed as a HOL       *)
(* proof. Everything is done here in OCaml by primitive inference, with no   *)
(* external tools.                                                           *)
(*                                                                           *)
(* The solver itself (sat_create, sat_newvar, sat_addclause, sat_solve and   *)
(* sat_prove below) works on clauses of numbered literals, each clause with  *)
(* a theorem or a derivation from other clauses, and calls a given function  *)
(* on each full assignment that it finds. That is how the SMT rule of        *)
(* "smt.ml" is built on it: there the function consults solvers for theories *)
(* and adds clauses that rule the assignment out.                            *)
(*                                                                           *)
(* The representation of clauses as theorems is that of the Minisat          *)
(* interface (Hasan Amjad).                                                  *)
(* ========================================================================= *)

needs "impconv.ml";;

let sat_max_conflicts = ref 200000;;    (* limit on conflicts in a search   *)

(* ------------------------------------------------------------------------- *)
(* Clauses as theorems. A clause is represented by a theorem A |- F with one *)
(* hypothesis for each literal, saying that the literal is false: for a      *)
(* literal `p` the hypothesis is `p <=> F`, and for a literal `~p` it is `p` *)
(* (the same "dual" form as the Minisat interface uses). Resolution of two   *)
(* clauses on `v` is then just three primitive inferences. Here th_pos is    *)
(* the clause containing `v` and th_neg the one containing `~v`.             *)
(* ------------------------------------------------------------------------- *)

let SAT_RESOLVE =
  let p = `p:bool` and f = `F` in
  let pth = UNDISCH(TAUT `F ==> p`) in
  fun v th_pos th_neg ->
    EQ_MP (DEDUCT_ANTISYM_RULE (INST [mk_iff(v,f),p] pth) th_pos)
          (DEDUCT_ANTISYM_RULE (INST [v,p] pth) th_neg);;

(* ------------------------------------------------------------------------- *)
(* Put literal hypotheses into that form: `~p` becomes `p <=> F`, and        *)
(* `~p <=> F` becomes `p`. To be used only on theorems all of whose          *)
(* hypotheses are literals of a clause.                                      *)
(* ------------------------------------------------------------------------- *)

let SAT_LITFIX =
  let p = `p:bool` in
  let pth_neg = UNDISCH(TAUT `(p <=> F) ==> ~p`)
  and pth_pos = UNDISCH(TAUT `p ==> (~p <=> F)`) in
  let rec fix th hs =
    match hs with
      [] -> th
    | Comb(Const("~",_),r)::_ ->
        let th' = PROVE_HYP (INST [r,p] pth_neg) th in fix th' (hyp th')
    | Comb(Comb(Const("=",_),Comb(Const("~",_),r)),Const("F",_))::_ ->
        let th' = PROVE_HYP (INST [r,p] pth_pos) th in fix th' (hyp th')
    | _::hs' -> fix th hs' in
  fun th -> fix th (hyp th);;

(* ------------------------------------------------------------------------- *)
(* View a formula as a clause: sat_disjuncts gives its literals, breaking up *)
(* disjunctions, implications and negated conjunctions, and SAT_FALSIFY      *)
(* proves it false under the assumption that all those literals are, with    *)
(* the assumptions in the dual form above: A |- tm <=> F.                    *)
(* ------------------------------------------------------------------------- *)

let sat_disjuncts =
  let rec fl tm acc =
    match tm with
      Comb(Comb(Const("\\/",_),l),r) -> fl l (fl r acc)
    | Comb(Comb(Const("==>",_),l),r) -> vl l (fl r acc)
    | Comb(Const("~",_),l) -> vl l acc
    | _ -> tm::acc
  and vl tm acc =
    match tm with
      Comb(Comb(Const("/\\",_),l),r) -> vl l (vl r acc)
    | Comb(Const("~",_),l) -> fl l acc
    | _ -> mk_neg tm::acc in
  fun tm -> fl tm [];;

let SAT_FALSIFY =
  let f = `F` in
  let pth_or = TAUT `F \/ F <=> F` and pth_imp = TAUT `T ==> F <=> F`
  and pth_and = TAUT `T /\ T <=> T`
  and pth_nt = TAUT `~T <=> F` and pth_nf = TAUT `~F <=> T` in
  let rec fl tm =
    match tm with
      Comb(Comb(Const("\\/",_) as op,l),r) ->
        TRANS (MK_COMB(AP_TERM op (fl l),fl r)) pth_or
    | Comb(Comb(Const("==>",_) as op,l),r) ->
        TRANS (MK_COMB(AP_TERM op (vl l),fl r)) pth_imp
    | Comb(Const("~",_) as op,l) -> TRANS (AP_TERM op (vl l)) pth_nt
    | _ -> ASSUME(mk_iff(tm,f))
  and vl tm =
    match tm with
      Comb(Comb(Const("/\\",_) as op,l),r) ->
        TRANS (MK_COMB(AP_TERM op (vl l),vl r)) pth_and
    | Comb(Const("~",_) as op,l) -> TRANS (AP_TERM op (fl l)) pth_nf
    | _ -> EQT_INTRO(ASSUME tm) in
  fl;;

(* ------------------------------------------------------------------------- *)
(* Split a theorem into "conjuncts" in a general sense.                      *)
(* ------------------------------------------------------------------------- *)

let SAT_CONJUNCTS =
  let p = `p:bool` and q = `q:bool` in
  let rule tm =
    let pth = UNDISCH(TAUT tm) in
    fun a b th -> PROVE_HYP th (INST [a,p; b,q] pth) in
  let and1 = rule `p /\ q ==> p` and and2 = rule `p /\ q ==> q`
  and or1 = rule `~(p \/ q) ==> ~p` and or2 = rule `~(p \/ q) ==> ~q`
  and imp1 = rule `~(p ==> q) ==> p` and imp2 = rule `~(p ==> q) ==> ~q`
  and nn = rule `~ ~p ==> p` in
  let rec split th acc =
    match concl th with
      Comb(Comb(Const("/\\",_),a),b) ->
        split (and1 a b th) (split (and2 a b th) acc)
    | Comb(Const("~",_),Comb(Comb(Const("\\/",_),a),b)) ->
        split (or1 a b th) (split (or2 a b th) acc)
    | Comb(Const("~",_),Comb(Comb(Const("==>",_),a),b)) ->
        split (imp1 a b th) (split (imp2 a b th) acc)
    | Comb(Const("~",_),Comb(Const("~",_),a)) -> split (nn a a th) acc
    | _ -> th::acc in
  fun th -> split th [];;

(* ------------------------------------------------------------------------- *)
(* The SAT solver: conflict-driven clause learning with two watched          *)
(* literals, first-UIP learning, a move-to-front decision queue, phase       *)
(* saving, restarts, and forgetting of the less useful learned clauses.      *)
(* Variables are numbered from 0; the literals of variable v are 2 * v       *)
(* (positive) and 2 * v + 1 (negative).                                      *)
(*                                                                           *)
(* Each clause has a proof: either a theorem (made only if needed) or a      *)
(* resolution chain: a starting clause, then a list of (literal,clause)      *)
(* where the clause contains the literal and is resolved on it with the      *)
(* result so far. Every variable set at decision level 0 has a one-literal   *)
(* clause as its reason, so that such variables can be resolved away.        *)
(* ------------------------------------------------------------------------- *)

type sat_proof =
    Sat_thm of thm Lazy.t
  | Sat_chain of int * (int * int) list;;

type sat_solver =
 {mutable nvars : int;
  mutable vterm : term array;           (* variable: its HOL term           *)
  mutable value : int array;            (* literal: 1 true, -1 false, 0     *)
  mutable level : int array;            (* variable: decision level         *)
  mutable reason : int array;           (* variable: implying clause or -1  *)
  mutable phase : int array;            (* variable: literal last true      *)
  mutable tpos : int array;             (* variable: position on the trail  *)
  mutable seen : bool array;            (* variable: mark for analysis      *)
  mutable trail : int array;            (* literals in order of assignment  *)
  mutable ntrail : int;
  mutable qhead : int;                  (* next literal to propagate        *)
  mutable tlim : int array;             (* trail size at each decision      *)
  mutable dlevel : int;
  mutable clauses : int array array;
  mutable proofs : sat_proof array;
  mutable nclauses : int;
  mutable watches : int list array;     (* literal: clauses watching it     *)
  mutable learnts : (int * int) list;   (* learned clauses, with a measure  *)
  mutable nlearnts : int;               (*   of how useful each should be   *)
  mutable vprev : int array;            (* decision queue, newest first     *)
  mutable vnext : int array;
  mutable vstamp : int array;
  mutable vhead : int;
  mutable vsearch : int;                (* all newer variables are assigned *)
  mutable nstamp : int;
  mutable empty : int;                  (* the empty clause, or -1          *)
  mutable nconflicts : int;
  mutable ndecisions : int;
  mutable restart : int};;              (* conflicts until next restart     *)

let sat_grow a n d =
  if n < Array.length a then a else
  let b = Array.make (2 * n + 16) d in
  Array.blit a 0 b 0 (Array.length a); b;;

let sat_create() =
 {nvars = 0; vterm = [||]; value = [||]; level = [||]; reason = [||];
  phase = [||]; tpos = [||]; seen = [||]; trail = [||]; ntrail = 0;
  qhead = 0; tlim = [||]; dlevel = 0; clauses = [||]; proofs = [||];
  nclauses = 0; learnts = []; nlearnts = 0;
  watches = [||]; vprev = [||]; vnext = [||]; vstamp = [||]; vhead = -1;
  vsearch = -1; nstamp = 0; empty = -1; nconflicts = 0; ndecisions = 0;
  restart = 100};;

let sat_newvar s tm =
  let v = s.nvars in
  s.nvars <- v + 1;
  s.vterm <- sat_grow s.vterm v tm;
  s.value <- sat_grow s.value (2 * v + 1) 0;
  s.watches <- sat_grow s.watches (2 * v + 1) [];
  s.level <- sat_grow s.level v 0;
  s.reason <- sat_grow s.reason v (-1);
  s.phase <- sat_grow s.phase v 0;
  s.tpos <- sat_grow s.tpos v 0;
  s.seen <- sat_grow s.seen v false;
  s.trail <- sat_grow s.trail v 0;
  s.tlim <- sat_grow s.tlim (v + 1) 0;
  s.vprev <- sat_grow s.vprev v (-1);
  s.vnext <- sat_grow s.vnext v (-1);
  s.vstamp <- sat_grow s.vstamp v 0;
  s.vterm.(v) <- tm; s.phase.(v) <- 2 * v + 1;
  s.vprev.(v) <- -1; s.vnext.(v) <- s.vhead;
  if s.vhead >= 0 then s.vprev.(s.vhead) <- v;
  s.vhead <- v; s.nstamp <- s.nstamp + 1; s.vstamp.(v) <- s.nstamp;
  s.vsearch <- v; v;;

let sat_newclause s c prf =
  let i = s.nclauses in
  s.nclauses <- i + 1;
  s.clauses <- sat_grow s.clauses i [||];
  s.proofs <- sat_grow s.proofs i prf;
  s.clauses.(i) <- c; s.proofs.(i) <- prf; i;;

(* ------------------------------------------------------------------------- *)
(* Resolve a clause, all of whose literals except possibly "keep" are false  *)
(* at level 0, with the unit clauses for those literals.                     *)
(* ------------------------------------------------------------------------- *)

let sat_units s i keep =
  let c = s.clauses.(i) in
  Sat_chain(i,itlist (fun q acc ->
    if q = keep then acc else (q lxor 1,s.reason.(q lsr 1))::acc)
   (Array.to_list c) []);;

let sat_enqueue s l r =
  let v = l lsr 1 in
  let r' = if s.dlevel = 0 && Array.length s.clauses.(r) > 1
           then sat_newclause s [|l|] (sat_units s r l) else r in
  s.value.(l) <- 1; s.value.(l lxor 1) <- -1;
  s.level.(v) <- s.dlevel; s.reason.(v) <- r'; s.phase.(v) <- l;
  s.tpos.(v) <- s.ntrail;
  s.trail.(s.ntrail) <- l; s.ntrail <- s.ntrail + 1;;

let sat_backtrack s lev =
  if s.dlevel > lev then
   (let n = s.tlim.(lev) in
    for i = s.ntrail - 1 downto n do
      let l = s.trail.(i) in
      let v = l lsr 1 in
      s.value.(l) <- 0; s.value.(l lxor 1) <- 0;
      if s.vsearch < 0 || s.vstamp.(v) > s.vstamp.(s.vsearch)
      then s.vsearch <- v
    done;
    s.ntrail <- n; s.qhead <- n; s.dlevel <- lev);;

(* ------------------------------------------------------------------------- *)
(* Add a clause, given as a list of literals perhaps with repetitions: but   *)
(* nothing is done if it contains both a literal and its negation. This is   *)
(* to be used only at decision level 0.                                      *)
(* ------------------------------------------------------------------------- *)

let sat_addclause s lits prf =
  let lits = setify lits in
  if exists (fun l -> l land 1 = 0 && mem (l + 1) lits) lits then () else
  let c = Array.of_list
   (sort (fun l l' -> s.value.(l) >= s.value.(l')) lits) in
  let i = sat_newclause s c prf in
  let n = Array.length c in
  if n = 0 then s.empty <- i
  else if s.value.(c.(0)) = -1 then
    s.empty <- sat_newclause s [||] (sat_units s i (-1))
  else if s.value.(c.(0)) = 1 then ()
  else if n = 1 || s.value.(c.(1)) = -1 then sat_enqueue s c.(0) i
  else
   (s.watches.(c.(0)) <- i::s.watches.(c.(0));
    s.watches.(c.(1)) <- i::s.watches.(c.(1)));;

(* ------------------------------------------------------------------------- *)
(* Unit propagation; returns a clause that has become false, or -1.          *)
(* ------------------------------------------------------------------------- *)

let sat_propagate s =
  let confl = ref (-1) in
  while !confl < 0 && s.qhead < s.ntrail do
    let fl = s.trail.(s.qhead) lxor 1 in
    s.qhead <- s.qhead + 1;
    let rec scan ws =
      match ws with
        [] -> ()
      | i::rest ->
          let c = s.clauses.(i) in
          if c.(0) = fl then (c.(0) <- c.(1); c.(1) <- fl);
          if s.value.(c.(0)) = 1 then
           (s.watches.(fl) <- i::s.watches.(fl); scan rest)
          else
            let n = Array.length c in
            let k = ref 2 in
            while !k < n && s.value.(c.(!k)) = -1 do incr k done;
            if !k < n then
             (c.(1) <- c.(!k); c.(!k) <- fl;
              s.watches.(c.(1)) <- i::s.watches.(c.(1)); scan rest)
            else if s.value.(c.(0)) = -1 then
             (confl := i;
              s.watches.(fl) <- List.rev_append ws s.watches.(fl))
            else
             (s.watches.(fl) <- i::s.watches.(fl);
              sat_enqueue s c.(0) i; scan rest) in
    let ws = s.watches.(fl) in
    s.watches.(fl) <- []; scan ws
  done;
  !confl;;

(* ------------------------------------------------------------------------- *)
(* Move a variable to the front of the decision queue.                       *)
(* ------------------------------------------------------------------------- *)

let sat_bump s v =
  if s.vhead <> v then
   (let p = s.vprev.(v) and n = s.vnext.(v) in
    s.vnext.(p) <- n;
    if n >= 0 then s.vprev.(n) <- p;
    s.vprev.(v) <- -1; s.vnext.(v) <- s.vhead;
    s.vprev.(s.vhead) <- v; s.vhead <- v);
  s.nstamp <- s.nstamp + 1; s.vstamp.(v) <- s.nstamp;
  if s.value.(2 * v) = 0 then s.vsearch <- v;;

(* ------------------------------------------------------------------------- *)
(* Learn a clause from a conflict by resolving back to the first unique      *)
(* implication point, then backjump and assert it. A literal of the clause   *)
(* is then dropped if all the other literals of its reason are in the clause *)
(* (or false at level 0): that is one more resolution step. Taking the       *)
(* literals latest first means such a step never brings back a literal that  *)
(* was dropped earlier. A clause of more than two literals is recorded with  *)
(* the number of decision levels its literals come from: the fewer, the more *)
(* useful it tends to be later.                                              *)
(* ------------------------------------------------------------------------- *)

let sat_analyze s confl =
  let learnt = ref [] and chain = ref [] and units = ref []
  and marked = ref [] and count = ref 0 in
  let visit i p =
    Array.iter (fun q ->
      let v = q lsr 1 in
      if q <> p && not s.seen.(v) then
       (s.seen.(v) <- true; marked := v :: !marked;
        if s.level.(v) = 0 then
          units := (q lxor 1,s.reason.(v)) :: !units
        else if s.level.(v) = s.dlevel then incr count
        else learnt := q :: !learnt)) s.clauses.(i) in
  visit confl (-1);
  let i = ref (s.ntrail - 1) and uip = ref (-1) in
  while !uip < 0 do
    while not s.seen.(s.trail.(!i) lsr 1) do decr i done;
    let p = s.trail.(!i) in
    decr i; decr count;
    if !count = 0 then uip := p else
    let r = s.reason.(p lsr 1) in
    chain := (p,r) :: !chain; visit r p
  done;
  let redundant q =
    let r = s.reason.(q lsr 1) in
    r >= 0 &&
    Array.for_all (fun u -> s.seen.(u lsr 1) || s.level.(u lsr 1) = 0)
                  s.clauses.(r) &&
    (chain := (q lxor 1,r) :: !chain; visit r (q lxor 1); true) in
  let rest = rev_itlist (fun q acc -> if redundant q then acc else q::acc)
    (sort (fun l l' -> s.tpos.(l lsr 1) >= s.tpos.(l' lsr 1)) !learnt) [] in
  let rest = rev rest in
  List.iter (sat_bump s)
   (sort (fun v v' -> s.vstamp.(v) <= s.vstamp.(v'))
         (filter (fun v -> s.level.(v) > 0) !marked));
  List.iter (fun v -> s.seen.(v) <- false) !marked;
  let c = Array.of_list((!uip lxor 1)::rest) in
  let k = sat_newclause s c (Sat_chain(confl,List.rev_append !chain !units)) in
  if Array.length c > 2 then
   (let levels = setify(map (fun q -> s.level.(q lsr 1)) (Array.to_list c)) in
    s.learnts <- (length levels,k)::s.learnts;
    s.nlearnts <- s.nlearnts + 1);
  sat_backtrack s (if rest = [] then 0 else s.level.(hd rest lsr 1));
  if rest <> [] then
   (s.watches.(c.(0)) <- k::s.watches.(c.(0));
    s.watches.(c.(1)) <- k::s.watches.(c.(1)));
  sat_enqueue s c.(0) k;;

(* ------------------------------------------------------------------------- *)
(* Forget the less useful half of the recorded learned clauses. This is to   *)
(* be used at decision level 0, when none of them is the reason for an       *)
(* assignment. They stay in the table of clauses, since the proofs of later  *)
(* clauses may depend on them, but are no longer watched.                    *)
(* ------------------------------------------------------------------------- *)

let sat_reduce s =
  let l = sort (fun (m,_) (m',_) -> m <= m') s.learnts in
  let keep,drop = chop_list (length l / 2) l in
  let dropped = Hashtbl.create 1000 in
  List.iter (fun (_,k) -> Hashtbl.add dropped k ()) drop;
  for l = 0 to 2 * s.nvars - 1 do
    s.watches.(l) <-
      filter (fun k -> not (Hashtbl.mem dropped k)) s.watches.(l)
  done;
  s.learnts <- keep; s.nlearnts <- length keep;;

(* ------------------------------------------------------------------------- *)
(* The main loop. When all variables are assigned, "final" is called; it     *)
(* may backtrack to level 0 and add clauses, returning true, or accept the   *)
(* assignment by returning false. Returns the index of the empty clause, or  *)
(* fails if an assignment is accepted. Learned clauses are forgotten when    *)
(* there are too many compared with the clauses given, the allowance being   *)
(* raised a little each time.                                                *)
(* ------------------------------------------------------------------------- *)

let sat_solve s final =
  let limit = ref (1000 + s.nclauses / 3) in
  let rec solve() =
    if s.empty >= 0 then s.empty else
    let confl = sat_propagate s in
    if confl >= 0 then
      if s.dlevel = 0 then sat_newclause s [||] (sat_units s confl (-1)) else
       (sat_analyze s confl;
        s.nconflicts <- s.nconflicts + 1;
        if s.nconflicts > !sat_max_conflicts
        then failwith "too many conflicts" else
        if s.nconflicts >= s.restart then
         (s.restart <- s.nconflicts + 100 + s.nconflicts / 2;
          sat_backtrack s 0);
        if s.nlearnts > !limit then
         (sat_backtrack s 0; sat_reduce s; limit := !limit + 500);
        solve())
    else
     (while s.vsearch >= 0 && s.value.(2 * s.vsearch) <> 0 do
        s.vsearch <- s.vnext.(s.vsearch)
      done;
      if s.vsearch >= 0 then
       (s.tlim.(s.dlevel) <- s.ntrail; s.dlevel <- s.dlevel + 1;
        s.ndecisions <- s.ndecisions + 1;
        s.reason.(s.vsearch) <- -1;
        let l = s.phase.(s.vsearch) in
        let v = l lsr 1 in
        s.value.(l) <- 1; s.value.(l lxor 1) <- -1;
        s.level.(v) <- s.dlevel; s.tpos.(v) <- s.ntrail;
        s.trail.(s.ntrail) <- l; s.ntrail <- s.ntrail + 1;
        solve())
      else if final() then solve()
      else failwith "satisfiable") in
  solve();;

(* ------------------------------------------------------------------------- *)
(* Construct the theorem for a clause, replaying just the resolution steps   *)
(* that it depends on.                                                       *)
(* ------------------------------------------------------------------------- *)

let sat_prove s k =
  let need = Array.make (k + 1) false in
  let rec mark l =
    match l with
      [] -> ()
    | i::rest ->
        if need.(i) then mark rest else
         (need.(i) <- true;
          match s.proofs.(i) with
            Sat_chain(j,steps) -> mark (j::map snd steps @ rest)
          | _ -> mark rest) in
  mark [k];
  let ths = Array.make (k + 1) TRUTH in
  for i = 0 to k do
    if need.(i) then
      ths.(i) <-
       (match s.proofs.(i) with
          Sat_thm l -> Lazy.force l
        | Sat_chain(j,steps) ->
            rev_itlist (fun (p,d) th ->
              let v = s.vterm.(p lsr 1) in
              if p land 1 = 0 then SAT_RESOLVE v ths.(d) th
              else SAT_RESOLVE v th ths.(d)) steps ths.(j))
  done;
  ths.(k);;

(* ------------------------------------------------------------------------- *)
(* Variables for formulas. A formula built by a propositional connective     *)
(* gets a variable defined by clauses in the usual (Tseitin) way; each such  *)
(* clause is an instance of a tautology proved in advance. But there is no   *)
(* need for new symbols in the logic: the variable simply stands for the     *)
(* formula itself. Anything else is an atom.                                 *)
(*                                                                           *)
(* Given the variable v made for a formula tm and a function for the         *)
(* literals of other formulas, sat_define adds the clauses that define v and *)
(* returns the kind of formula (0 for an atom, 1-5 for one built by /\, \/,  *)
(* ==>, <=> or a conditional, and 6 for T or F) with the literals of its     *)
(* parts.                                                                    *)
(* ------------------------------------------------------------------------- *)

let sat_definitions =
  let f = `F` in
  let dual l = if is_neg l then rand l else mk_iff(l,f) in
  let clause c = c,UNDISCH_ALL(TAUT(itlist (curry mk_imp o dual) c f)) in
  let definition k tm cls =
    fst(dest_const(fst(strip_comb tm))),(k,tm,map clause cls) in
  [definition 1 `p /\ q`
    [[`~(p /\ q)`; `p:bool`]; [`~(p /\ q)`; `q:bool`];
     [`p /\ q`; `~p`; `~q`]];
   definition 2 `p \/ q`
    [[`p \/ q`; `~p`]; [`p \/ q`; `~q`]; [`~(p \/ q)`; `p:bool`; `q:bool`]];
   definition 3 `p ==> q`
    [[`p ==> q`; `p:bool`]; [`p ==> q`; `~q`];
     [`~(p ==> q)`; `~p`; `q:bool`]];
   definition 4 `(p:bool) = q`
    [[`~(p <=> q)`; `~p`; `q:bool`]; [`~(p <=> q)`; `p:bool`; `~q`];
     [`p <=> q`; `p:bool`; `q:bool`]; [`p <=> q`; `~p`; `~q`]];
   definition 5 `if r then p:bool else q`
    [[`~(if r then p:bool else q)`; `~r`; `p:bool`];
     [`~(if r then p:bool else q)`; `r:bool`; `q:bool`];
     [`if r then p:bool else q`; `~r`; `~p`];
     [`if r then p:bool else q`; `r:bool`; `~q`];
     [`~(if r then p:bool else q)`; `p:bool`; `q:bool`];
     [`if r then p:bool else q`; `~p`; `~q`]]];;

let sat_define =
  let p = `p:bool` and q = `q:bool` and r = `r:bool`
  (* These two are shared by all calls, so they are made now: a lazy value
     must not be forced in two domains at once *)
  and tth = Sat_thm(Lazy.from_val(UNDISCH(TAUT `(T <=> F) ==> F`)))
  and fth = Sat_thm(Lazy.from_val(ASSUME `F`)) in
  fun s (lit:term->int) v tm ->
    let define name args =
      let k,ptm,cls = assoc name sat_definitions in
      let ilist = zip args (fst(chop_list (length args) [p; q; r])) in
      let ls = map (fun (t,x) -> x,lit t) ilist in
      let lit' tm = if tm = ptm then 2 * v else assoc tm ls in
      let lit tm = if is_neg tm then lit' (rand tm) lxor 1 else lit' tm in
      List.iter (fun (c,th) ->
        sat_addclause s (map lit c)
         (Sat_thm(lazy(SAT_LITFIX(INST ilist th))))) cls;
      k,map snd ls in
    match tm with
      Comb(Comb(Const("/\\",_),a),b) -> define "/\\" [a;b]
    | Comb(Comb(Const("\\/",_),a),b) -> define "\\/" [a;b]
    | Comb(Comb(Const("==>",_),a),b) -> define "==>" [a;b]
    | Comb(Comb(Const("=",Tyapp("fun",[Tyapp("bool",[]);_])),a),b) ->
        define "=" [a;b]
    | Comb(Comb(Comb(Const("COND",
         Tyapp("fun",[_;Tyapp("fun",[Tyapp("bool",[]);_])])),c),a),b) ->
        define "COND" [a;b;c]
    | Const("T",_) -> sat_addclause s [2 * v] tth; 6,[]
    | Const("F",_) -> sat_addclause s [2 * v + 1] fth; 6,[]
    | _ -> 0,[];;

(* ------------------------------------------------------------------------- *)
(* A standard form of a term under alpha-conversion, so that terms differing *)
(* only in the names of bound variables can be looked up as the same thing:  *)
(* each bound variable is renamed according to the number of binders around  *)
(* it, passing over any name that a free variable of the term has (with the  *)
(* same type), so that none is captured.                                     *)
(* ------------------------------------------------------------------------- *)

let sat_alpha =
  let rec has_abs tm =
    match tm with
      Abs(_,_) -> true
    | Comb(f,x) -> has_abs f || has_abs x
    | _ -> false in
  let rec canon fvs n env tm =
    match tm with
      Var(_,_) -> (try assoc tm env with Failure _ -> tm)
    | Comb(f,x) -> mk_comb(canon fvs n env f,canon fvs n env x)
    | Abs(v,b) ->
        let v' = mk_var("%" ^ string_of_int n,type_of v) in
        if mem v' fvs then canon fvs (n + 1) env tm
        else mk_abs(v',canon fvs (n + 1) ((v,v')::env) b)
    | _ -> tm in
  fun tm -> if has_abs tm then canon (frees tm) 0 [] tm else tm;;

(* ------------------------------------------------------------------------- *)
(* The rule. The truth values T and F are first simplified away, together    *)
(* with double negations. (This is also needed for the theorems of clauses   *)
(* to be put together correctly: a formula `p <=> F` would be confused with  *)
(* the hypothesis saying that the literal `p` is false.) Bound variables are *)
(* given standard names, so that atoms differing only in those are the same  *)
(* atom. Then the negation of the formula is asserted, as one clause for     *)
(* each of its conjuncts, and the refutation found gives the formula itself. *)
(* ------------------------------------------------------------------------- *)

let SAT_TRUTH_CLAUSES = TAUT
 `((p <=> F) <=> ~p) /\ ((F <=> p) <=> ~p) /\
  ((p <=> T) <=> p) /\ ((T <=> p) <=> p) /\
  (T /\ p <=> p) /\ (p /\ T <=> p) /\
  (F /\ p <=> F) /\ (p /\ F <=> F) /\
  (T \/ p <=> T) /\ (p \/ T <=> T) /\
  (F \/ p <=> p) /\ (p \/ F <=> p) /\
  (T ==> p <=> p) /\ (p ==> T <=> T) /\
  (F ==> p <=> T) /\ (p ==> F <=> ~p) /\
  (~T <=> F) /\ (~F <=> T) /\ (~ ~p <=> p)`;;

let SAT_RULE =
  let t = `T` and f = `F`
  and conv =
    GEN_REWRITE_CONV TOP_DEPTH_CONV [SAT_TRUTH_CLAUSES; COND_CLAUSES] in
  let prove tm =
    let s = sat_create() and vars = Hashtbl.create 1000 in
    let rec lit tm =
      match tm with
        Comb(Const("~",_),t) -> lit t lxor 1
      | _ -> try 2 * Hashtbl.find vars tm with Not_found ->
             let v = sat_newvar s tm in
             Hashtbl.add vars tm v;
             ignore(sat_define s lit v tm);
             2 * v in
    List.iter (fun th ->
      let c = concl th in
      sat_addclause s (if c = f then [] else map lit (sat_disjuncts c))
       (Sat_thm(lazy(if c = f then th else EQ_MP (SAT_FALSIFY c) th))))
     (SAT_CONJUNCTS(ASSUME(mk_neg tm)));
    let k = try sat_solve s (fun () -> false)
            with Failure msg ->
              failwith(if msg = "satisfiable" then "SAT_RULE: not a tautology"
                       else "SAT_RULE: " ^ msg) in
    CCONTR tm (sat_prove s k) in
  fun tm ->
    let eth = conv tm in
    let tm' = rand(concl eth) in
    EQ_MP (SYM eth) (if tm' = t then TRUTH else prove (sat_alpha tm'));;

(* ------------------------------------------------------------------------- *)
(* Tactics: for a goal that is a tautology in itself, or given the           *)
(* assumptions.                                                              *)
(* ------------------------------------------------------------------------- *)

let (SAT_TAC:tactic) = fun (asl,w) -> ACCEPT_TAC (SAT_RULE w) (asl,w);;

let (ASM_SAT_TAC:tactic) = REPEAT(POP_ASSUM MP_TAC) THEN SAT_TAC;;
