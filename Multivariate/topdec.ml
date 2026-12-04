(* ========================================================================= *)
(* Decision procedure for universal statements of general topology.          *)
(*                                                                           *)
(* TOPDEC_RULE proves statements about one topology "top" and its            *)
(* subtopologies "subtopology top u", built from                             *)
(*                                                                           *)
(*   sets:   variables (or any other terms, treated as variables), {},       *)
(*           (:A), topspace top, UNION, INTER, DIFF,                         *)
(*           top interior_of s, top closure_of s, top frontier_of s          *)
(*   atoms:  s SUBSET t, s PSUBSET t, s = t, DISJOINT s t, open_in top s,    *)
(*           closed_in top s, x IN s, connected_in top s,                    *)
(*           connected_space top, separated_in top s t                       *)
(*           (anything else is left uninterpreted)                           *)
(*   logic:  ~, /\, \/, ==>, <=>, with universal quantifiers in front or     *)
(*           in conclusions, and existential ones in hypotheses; also the    *)
(*           pointwise forms !x. x IN s ==> x IN t, !x. x IN s <=> x IN t,   *)
(*           !x. x IN s, !x. ~(x IN s) and ?x. x IN s anywhere               *)
(*                                                                           *)
(* whenever they hold in all topological spaces.  Otherwise it prints a      *)
(* finite counter-model and fails.  The search always ends in one of these   *)
(* two ways, so this is a decision procedure for the language.  A statement  *)
(* with no topological notion in it is treated as one about an arbitrary     *)
(* topology; if it mentions several topologies, each in turn is taken as     *)
(* the one it is about, and what is said of the others is left               *)
(* uninterpreted.  TOPDEC_TAC applies the rule to a goal, ignoring the       *)
(* assumptions, and ASM_TOPDEC_TAC uses them too.  TOPDEC_SEARCH_TAC goes    *)
(* a little beyond the language, by trying witnesses for existential goals   *)
(* and instances of universally quantified assumptions (see the end of       *)
(* this file).  There are a few examples at the end of this file, and        *)
(* many more, with tests, in Examples/topdec_tests.ml.                       *)
(*                                                                           *)
(* If parts of the statement are outside this language, they are treated     *)
(* as variables; a failure then only means that the statement cannot be      *)
(* proved on that reading, and the report lists those parts.  It also        *)
(* lists any variable that is used both as a point and as a proposition,     *)
(* as can happen when the points have type bool: its two uses are treated    *)
(* as unrelated.  The type of points is always treated as arbitrary: a       *)
(* statement about a particular finite type can be a theorem and still be    *)
(* reported as not valid, when every counter-model has more points than      *)
(* the type.  And "all topological spaces" is meant: a statement that is     *)
(* true in the euclidean spaces but not in general, for instance because     *)
(* they are connected, is not valid.                                         *)
(*                                                                           *)
(* Counter-models are printed unless topdec_show_countermodel is set to      *)
(* false.  With topdec_verbose set, the sizes of the derivations, the        *)
(* instances of connectedness used and the witnesses and instances found     *)
(* by TOPDEC_SEARCH_TAC are printed as well.                                 *)
(*                                                                           *)
(* How it works.  The search is done outside the logic by the module         *)
(* Topdec, which returns derivations in a tableau calculus for the modal     *)
(* logic S4.  Such a derivation is then turned into a HOL theorem, one       *)
(* inference per step.  The only topology used is in the two "jump"          *)
(* lemmas below: an open set contained in a set is contained in its          *)
(* interior, and an open set disjoint from a set is disjoint from its        *)
(* closure.  Subtopologies are rewritten away at the start.                  *)
(* Connectedness is handled by adding instances of its definition, chosen    *)
(* by Topdec, as hypotheses and then discharging them.  Limits on that       *)
(* search can be set with Topdec.conn_max_rounds and                         *)
(* Topdec.conn_work_limit; by default there are none.  Beyond a limit the    *)
(* rule fails with "gave up".                                                *)
(*                                                                           *)
(* Background.  Read interior as the modal operator "necessarily" and        *)
(* closure as "possibly".  McKinsey and Tarski showed that the equations     *)
(* between terms built from set variables by the Boolean operations,         *)
(* interior and closure that hold in all topological spaces are exactly      *)
(* the theorems of the modal logic S4, and that one which fails somewhere    *)
(* fails in a finite space.  A finite space is the same thing as a finite    *)
(* preorder, and that is what the counter-models printed here are.  They     *)
(* also showed that such an equation holds in all spaces as soon as it       *)
(* holds in the real line, or in any other separable metric space without    *)
(* isolated points, so for equations nothing is lost by asking for all       *)
(* spaces.  Deciding S4 is complete for polynomial space (Ladner).           *)
(*                                                                           *)
(*   J. C. C. McKinsey, "A solution of the decision problem for the Lewis    *)
(*     systems S2 and S4, with an application to topology", Journal of       *)
(*     Symbolic Logic 6 (1941), 117-134.                                     *)
(*   J. C. C. McKinsey and A. Tarski, "The algebra of topology", Annals      *)
(*     of Mathematics 45 (1944), 141-191.                                    *)
(*   R. E. Ladner, "The computational complexity of provability in           *)
(*     systems of modal propositional logic", SIAM Journal on Computing      *)
(*     6 (1977), 467-480.                                                    *)
(*                                                                           *)
(* The search is a tableau for S4 of the usual kind, with refinements        *)
(* that are standard in provers for modal and description logics: no new     *)
(* point is made where an earlier one on the same branch will do, results    *)
(* are remembered, case splits that a refutation does not depend on are      *)
(* not repeated, and facts are not taken apart before they can matter.       *)
(* For Boolean combinations of equations, and for points, little more is     *)
(* needed: a counter-model is put together from a part for each point        *)
(* that the statement requires to exist.  (Named points are what hybrid      *)
(* logic calls nominals.)  A richer unquantified language, with points,      *)
(* several spaces and continuous and closed maps between them, was           *)
(* decided by Cantone and Omodeo, by a reduction to a decidable fragment     *)
(* of set theory.                                                            *)
(*                                                                           *)
(*   D. Cantone and E. G. Omodeo, "On the decidability of formulae           *)
(*     involving continuous and closed functions", Proceedings of IJCAI      *)
(*     1989, 425-429.                                                        *)
(*                                                                           *)
(* With a predicate for connectedness the statements true in all spaces      *)
(* are still decidable, and the problem is complete for exponential time     *)
(* (Pratt-Hartmann; Kontchakov, Pratt-Hartmann, Wolter and                   *)
(* Zakharyaschev).  The method used here is not taken from that work.  A     *)
(* hypothesis that a set is connected is replaced by instances of the        *)
(* definition, one for each way of splitting the set that a failed           *)
(* attempt suggests, until the statement is proved or a counter-model has    *)
(* the right sets connected.  The comments on connectedness in the module    *)
(* Topdec argue that this always ends.  That argument was made for this      *)
(* procedure and has not been checked independently, and the bound it        *)
(* gives is far above exponential time.  But only termination rests on       *)
(* it: a theorem is proved by inference like any other, and a                *)
(* counter-model is checked by evaluating the statement in it.               *)
(*                                                                           *)
(*   I. Pratt-Hartmann, "A topological constraint language with component    *)
(*     counting", Journal of Applied Non-Classical Logics 12 (2002),         *)
(*     441-467.                                                              *)
(*   R. Kontchakov, I. Pratt-Hartmann, F. Wolter and M. Zakharyaschev,       *)
(*     "Spatial logics with connectedness predicates", Logical Methods in    *)
(*     Computer Science 6(3:7), 2010.                                        *)
(*                                                                           *)
(* The directory GL (Maggesi and Perini Brogi) has a decision procedure      *)
(* of a similar kind, also giving counter-models, for the provability        *)
(* logic GL.  There the modal logic and its completeness are formalized      *)
(* in HOL; here the modal logic appears only in the search.                  *)
(*                                                                           *)
(* Written by Claude Code (Fable 5.2) in December 2026.  The search          *)
(* tactic, the lazy treatment of facts and the shrinking of counter-models   *)
(* were taken over from a second implementation of the same procedure,       *)
(* made independently at the same time, whose examples are among the         *)
(* tests.                                                                    *)
(* ========================================================================= *)

needs "Multivariate/metric.ml";;

(* ========================================================================= *)
(* Decision procedure for universal statements about topological spaces.     *)
(*                                                                           *)
(* The statements are Boolean combinations of facts "the set t is empty",    *)
(* "the point x is in the set t" and "the set t is connected", where the     *)
(* sets t are built from set variables by union, intersection, difference,   *)
(* interior, closure and frontier.  All variables are implicitly             *)
(* universally quantified, and a statement is valid if it holds in every     *)
(* topological space.                                                        *)
(*                                                                           *)
(* Without connectedness the method is the classical one for the modal       *)
(* logic S4 (McKinsey and Tarski): a tableau search that ends either with    *)
(* a derivation, which is checked independently, or with a finite            *)
(* counter-model, that is, a finite preorder, which is checked by            *)
(* evaluating the statement in it.  The entry point is "decide".             *)
(*                                                                           *)
(* Connectedness is reduced to that case by adding instances of its          *)
(* definition as they are needed ("decide_conn"; see the comments there).    *)
(* That search also always ends with a derivation or a counter-model, but    *)
(* it can take very long, so limits on it can be set, beyond which the       *)
(* answer is "unknown".  By default there are none.                          *)
(*                                                                           *)
(* The semantics is the "relativized" one of HOL Light's general topology:   *)
(* there is a universe of points and, inside it, the space (a constant       *)
(* called Space here, corresponding to "topspace top").  Interior and        *)
(* closure are always subsets of the space, and a connected set is a         *)
(* subset of the space.  The ordinary reading, where the space is the        *)
(* whole universe, is the special case in which the hypothesis               *)
(* "Univ DIFF Space is empty" is added.                                      *)
(*                                                                           *)
(* This code knows nothing of HOL Light's terms and theorems.  It uses the   *)
(* list functions of HOL Light's library (map, itlist, mem, setify and so    *)
(* on) and its finite partial functions, for sets and tables; so with        *)
(* definitions of those it can also be compiled and tested on its own.  It   *)
(* is wrapped in one module because many of its names would clash with       *)
(* those of HOL Light.  (HOL Light's preprocessor requires constructor and   *)
(* module names to consist of one capital letter followed by lower-case      *)
(* letters.)                                                                 *)
(* ========================================================================= *)

module Topdec = struct

(* ------------------------------------------------------------------------- *)
(* Set terms, read as properties of a point.                                 *)
(* ------------------------------------------------------------------------- *)

type fm =
    Var of string
  | Empty
  | Univ
  | Space
  | Union of fm * fm
  | Inter of fm * fm
  | Diff of fm * fm
  | Interior of fm
  | Closure of fm
  | Frontier of fm

(* A signed term (true,t) says the current point is in t, (false,t) that     *)
(* it is not.                                                                *)

type sfm = bool * fm

let rec string_of_fm (f : fm) : string =
  match f with
    Var v -> v
  | Empty -> "EMPTY"
  | Univ -> "UNIV"
  | Space -> "SPACE"
  | Union(a,b) -> "(" ^ string_of_fm a ^ " UNION " ^ string_of_fm b ^ ")"
  | Inter(a,b) -> "(" ^ string_of_fm a ^ " INTER " ^ string_of_fm b ^ ")"
  | Diff(a,b) -> "(" ^ string_of_fm a ^ " DIFF " ^ string_of_fm b ^ ")"
  | Interior a -> "int(" ^ string_of_fm a ^ ")"
  | Closure a -> "cl(" ^ string_of_fm a ^ ")"
  | Frontier a -> "fr(" ^ string_of_fm a ^ ")"

(* ------------------------------------------------------------------------- *)
(* Statements.  Emp t says that t is empty; Mem(x,t) that the named point    *)
(* x is in t; Conn t that t is a connected subset of the space; Prop p is    *)
(* an uninterpreted proposition, and so is Cprop t, which stands for         *)
(* Conn t where connectedness is not interpreted.                            *)
(* ------------------------------------------------------------------------- *)

type stmt =
    Tt
  | Ff
  | Emp of fm
  | Mem of string * fm
  | Conn of fm
  | Prop of string
  | Cprop of fm
  | Not of stmt
  | And of stmt * stmt
  | Or of stmt * stmt
  | Imp of stmt * stmt
  | Iff of stmt * stmt

(* ------------------------------------------------------------------------- *)
(* Derivations.  Each one refutes a set of signed terms about one point.     *)
(*                                                                           *)
(*   Close t           t occurs with both signs                              *)
(*   Trivempty         (true,Empty) occurs                                   *)
(*   Trivuniv          (false,Univ) occurs                                   *)
(*   Alpha(s,p)        add the consequences of s, then p                     *)
(*   Beta(s,p1,p2)     case split on s                                       *)
(*   Splitspace(p1,p2) case split: the point is in the space, or it is not   *)
(*   Jump(d,bs,ds,p)   d is (true,Closure a) or (false,Interior a); the      *)
(*                     point is in Interior b for each b in bs and outside   *)
(*                     Closure c for each c in ds; p refutes the set of      *)
(*                     facts that a nearby point would then satisfy.         *)
(* ------------------------------------------------------------------------- *)

type proof =
    Close of fm
  | Trivempty
  | Trivuniv
  | Alpha of sfm * proof
  | Beta of sfm * proof * proof
  | Splitspace of proof * proof
  | Jump of sfm * fm list * fm list * proof

(* ------------------------------------------------------------------------- *)
(* One-step expansion of a signed term.                                      *)
(* ------------------------------------------------------------------------- *)

type expansion =
    Lit
  | Triv
  | Contra
  | Alph of sfm list
  | Bet of sfm list * sfm list
  | Needspace of sfm list

let expand (sf : sfm) : expansion =
  let (sg,f) = sf in
  match f with
    Var _ -> Lit
  | Space -> Lit
  | Empty -> if sg then Contra else Triv
  | Univ -> if sg then Triv else Contra
  | Union(a,b) ->
      if sg then Bet([(true,a)],[(true,b)])
      else Alph [(false,a); (false,b)]
  | Inter(a,b) ->
      if sg then Alph [(true,a); (true,b)]
      else Bet([(false,a)],[(false,b)])
  | Diff(a,b) ->
      if sg then Alph [(true,a); (false,b)]
      else Bet([(false,a)],[(true,b)])
  | Frontier a ->
      if sg then Alph [(true,Closure a); (false,Interior a)]
      else Bet([(false,Closure a)],[(true,Interior a)])
  | Interior a ->
      if sg then Alph [(true,Space); (true,a)] else Needspace []
  | Closure a ->
      if sg then Alph [(true,Space)] else Needspace [(false,a)]

(* Sets (of signed terms, and further on of signed statements) are finite    *)
(* partial functions of HOL Light's library whose values carry no            *)
(* information.  So undefined is the empty set, "defined s x" says whether   *)
(* x is in s, "undefine x s" takes it out, and "dom s" lists the elements    *)
(* in increasing order.                                                      *)

type 'a set = ('a,unit) func

let add (x : 'a) (s : 'a set) : 'a set = (x |-> ()) s

let add_all (l : 'a list) (s : 'a set) : 'a set = itlist add l s

let remove_all (l : 'a list) (s : 'a set) : 'a set = itlist undefine l s

let join (s : 'a set) (t : 'a set) : 'a set =
  combine (fun () () -> ()) (fun _ -> false) s t

(* Whether the set s contains one of the elements of l.                      *)

let uses (l : 'a list) (s : 'a set) : bool = exists (defined s) l

(* A finite partial function finds an entry by a hash value of its key,      *)
(* and that value depends on only a small part of a large key.  The tables   *)
(* below have long lists as keys, which often differ only far down, so       *)
(* each such list is paired with a number computed from all its elements.    *)
(* (Without this the search spends most of its time going through entries    *)
(* whose keys have the same hash value.)                                     *)

let hashed (l : 'a list) : int * 'a list =
  (rev_itlist (fun x h -> 31 * h + Hashtbl.hash x) l 0, l)

(* What a point near the current one must satisfy, for a given demand.       *)

let demand_fact (dem : sfm) : sfm =
  match dem with
    (true, Closure a) -> (true,a)
  | (false, Interior a) -> (false,a)
  | _ -> failwith "demand_fact"

let successor_facts (dem : sfm) (boxes : fm list) (dias : fm list)
                    (globals : sfm list) : sfm list =
  demand_fact dem :: (true,Space) ::
  (map (fun b -> (true, Interior b)) boxes @
   map (fun d -> (false, Closure d)) dias @ globals)

(* ------------------------------------------------------------------------- *)
(* Independent checker for derivations.                                      *)
(* ------------------------------------------------------------------------- *)

let rec check (globals : sfm list) (label : sfm set) (prf : proof) : unit =
  let need c = if not c then failwith "check: incorrect derivation" in
  match prf with
    Close f -> need (defined label (true,f) && defined label (false,f))
  | Trivempty -> need (defined label (true,Empty))
  | Trivuniv -> need (defined label (false,Univ))
  | Alpha(sf,p) ->
      need (defined label sf);
      let cs =
        (match expand sf with
           Alph cs -> cs
         | Needspace cs -> need (defined label (true,Space)); cs
         | _ -> failwith "check: Alpha applied to the wrong kind of term") in
      check globals (add_all cs label) p
  | Beta(sf,p1,p2) ->
      need (defined label sf);
      (match expand sf with
         Bet(c1,c2) ->
           check globals (add_all c1 label) p1;
           check globals (add_all c2 label) p2
       | _ -> failwith "check: Beta applied to the wrong kind of term")
  | Splitspace(p1,p2) ->
      check globals (add (true,Space) label) p1;
      check globals (add (false,Space) label) p2
  | Jump(dem,boxes,dias,p) ->
      need (defined label dem);
      need (defined label (true,Space));
      do_list (fun b -> need (defined label (true, Interior b))) boxes;
      do_list (fun d -> need (defined label (false, Closure d))) dias;
      check globals
        (add_all (successor_facts dem boxes dias globals) undefined) p

(* ------------------------------------------------------------------------- *)
(* The search.                                                               *)
(*                                                                           *)
(* A node is a set of signed terms about one point.  It is first saturated   *)
(* under the propositional rules, with case splits.  A saturated node that   *)
(* lies in the space then has demands: each (true,Closure a) asks for a      *)
(* nearby point in a, and each (false,Interior a) for a nearby point         *)
(* outside a.  Such a point inherits the facts that hold on a whole          *)
(* neighbourhood: membership of interiors and non-membership of closures.    *)
(* A demand is already met if an ancestor (or the node itself) contains      *)
(* everything the new point would start with; this check is what makes the   *)
(* search terminate, and in the counter-model it becomes an edge back to     *)
(* that ancestor.                                                            *)
(*                                                                           *)
(* Three things keep the search small.  A refutation records the facts it    *)
(* uses, so that case splits it does not depend on are not explored twice.   *)
(* Results are remembered: refutations always, and satisfiable nodes         *)
(* either for good or, while they depend on a node still being worked on,    *)
(* provisionally (see "pending" below).  And a fact that holds anyway, as    *)
(* long as no further variable is known to hold at the point, is not taken   *)
(* apart (see "is_idle" below).                                              *)
(*                                                                           *)
(* A node is refuted by any one demand that cannot be met, and the           *)
(* demands are tried in a fixed order (that of the terms, as "dom" lists     *)
(* them).  The order can matter a great deal, and no rule for it was found   *)
(* that is better throughout: trying first the demands that nearby points    *)
(* do not inherit, or giving each a small allowance of work first, makes     *)
(* some families of statements much faster and others much slower.           *)
(* ------------------------------------------------------------------------- *)

type mnode = { nid : int; nlabel : sfm set; mutable nsucc : int list }

(* A satisfiable node is returned with its number and the depth of the       *)
(* highest ancestor that its subtree refers back to (max_int if none).       *)

type result = Unsat of proof * sfm set * sfm set | Sat of int * int

let node_table : (int, mnode) func ref = ref undefined
let node_counter = ref 0

(* What is remembered about a set of facts (together with the global         *)
(* facts): that it is refuted, or that a node satisfies it.  Unknown stands  *)
(* for no entry.                                                             *)
(*                                                                           *)
(* A satisfiable node that refers back to ancestors is a model of its        *)
(* facts only as long as those ancestors remain, so it cannot be             *)
(* remembered for good.  It is remembered provisionally instead, with the    *)
(* depth of the highest ancestor it depends on, and is reused while that     *)
(* ancestor is being worked on.  The provisional entries form a stack.       *)
(* When an ancestor turns out to be satisfiable without referring further    *)
(* back, the entries made since work on it began become permanent; when      *)
(* it is abandoned, they are dropped.                                        *)

(* The key of an entry: the facts, in order and with their number as         *)
(* above, and the global facts.                                              *)

type key = (int * sfm list) * sfm list

type pending = { pkey : key; pnode : int; mutable plow : int }

type status =
    Refuted of proof * sfm set * sfm set
  | Model of int
  | Provisional of pending
  | Unknown

let cache : (key, status) func ref = ref undefined
let pending : pending list ref = ref []
let pending_count = ref 0

(* Drop, or make permanent, the entries above a given height of the stack.   *)

let rec pending_drop (height : int) : unit =
  if !pending_count > height then
    (match !pending with
       e :: rest ->
         cache := undefine e.pkey !cache;
         pending := rest; decr pending_count;
         pending_drop height
     | [] -> failwith "pending_drop")

let rec pending_keep (height : int) : unit =
  if !pending_count > height then
    (match !pending with
       e :: rest ->
         cache := (e.pkey |-> Model e.pnode) !cache;
         pending := rest; decr pending_count;
         pending_keep height
     | [] -> failwith "pending_keep")

(* The work done so far, counted in steps of the search, and a limit on it   *)
(* (no limit if it is 0).  The search fails with Giveup beyond the limit.    *)

exception Giveup

let work = ref 0
let work_limit = ref 0

let reset () =
  node_table := undefined;
  cache := undefined;
  pending := [];
  pending_count := 0;
  node_counter := 0

let new_node (label : sfm set) : mnode =
  incr node_counter;
  let n = { nid = !node_counter; nlabel = label; nsucc = [] } in
  node_table := (n.nid |-> n) !node_table;
  n

let is_branching (label : sfm set) (sf : sfm) : bool =
  match expand sf with
    Bet(_,_) -> true
  | Needspace _ ->
      not (defined label (true,Space)) && not (defined label (false,Space))
  | _ -> false

(* The path lists the ancestors, nearest first; the result is the number     *)
(* and the depth of the first one that contains all of init.                 *)

let rec blocker (path : (int * sfm set) list) (init : sfm list)
    : (int * int) option =
  match path with
    [] -> None
  | (id,label) :: rest ->
      if forall (defined label) init
      then Some(id, length rest)
      else blocker rest init

(* A refutation comes with the set of facts about the point that it          *)
(* actually uses, and the set of global facts used at points further away.   *)
(* When one branch of a case split is refuted without using its              *)
(* assumption, the split is unnecessary and the other branch is not          *)
(* explored at all.                                                          *)

(* A fact that the point is outside f needs no attention while f lies        *)
(* below a variable that is not known to hold at the point: variables hold   *)
(* at a point of a counter-model only if the search has said so.  Such       *)
(* facts are kept in the label untouched ("idle") until that changes;        *)
(* this is the lazy unfolding, or absorption, of description logic           *)
(* provers.                                                                  *)

let rec is_idle (label : sfm set) (f : fm) : bool =
  match f with
    Inter(a,b) -> below_idle label a || below_idle label b
  | Diff(a,_) -> below_idle label a
  | Interior a -> below_idle label a
  | Union(a,b) -> below_idle label a && below_idle label b
  | _ -> false

and below_idle (label : sfm set) (f : fm) : bool =
  match f with
    Var _ -> not (defined label (true,f))
  | _ -> is_idle label f

let rec saturate (globals : sfm list) (path : (int * sfm set) list)
                 (met : sfm -> bool) (label : sfm set) (idle : sfm list)
                 (todo : sfm list) : result =
  incr work;
  if !work_limit > 0 && !work > !work_limit then raise Giveup;
  match todo with
    [] -> modal globals path met label idle
  | first :: others ->
      (* Prefer rules that do not branch. *)
      let (sf,rest) =
        (try remove (fun x -> not (is_branching label x)) todo
         with Failure _ -> (first,others)) in
      let (sg,f) = sf in
      if defined label sf then saturate globals path met label idle rest
      else if defined label (not sg,f) then
        Unsat (Close f, add (true,f) (add (false,f) undefined), undefined)
      else if not sg && is_idle label f then
        (* The point is outside f unless more variables turn out to hold   *)
        (* at it, so f is not taken apart yet.                             *)
        saturate globals path met (add sf label) (sf :: idle) rest
      else
        (match expand sf with
           Lit ->
             let label' = add sf label in
             (* A variable holds: the facts that this wakes up are done. *)
             let woken =
               if not sg then [] else
               filter (fun (_,t) -> not (is_idle label' t)) idle in
             if woken = [] then saturate globals path met label' idle rest else
             saturate globals path met (remove_all woken label')
               (subtract idle woken)
               (woken @ rest)
         | Triv -> saturate globals path met (add sf label) idle rest
         | Contra ->
             Unsat ((if sg then Trivempty else Trivuniv), add sf undefined,
                    undefined)
         | Alph cs ->
             (match saturate globals path met (add sf label) idle
                             (cs @ rest) with
                Unsat(p,d,g) ->
                  if uses cs d
                  then Unsat (Alpha(sf,p), add sf (remove_all cs d), g)
                  else Unsat (p,d,g)
              | r -> r)
         | Bet(c1,c2) ->
             let label' = add sf label in
             let holds c = forall (defined label) c in
             (* One of the two cases holds already: nothing to do. *)
             if holds c1 || holds c2
             then saturate globals path met label' idle rest else
             (match saturate globals path met label' idle (c1 @ rest) with
                Unsat(p1,d1,g1) ->
                  if not (uses c1 d1) then Unsat (p1,d1,g1) else
                  (match saturate globals path met label' idle (c2 @ rest) with
                     Unsat(p2,d2,g2) ->
                       if not (uses c2 d2) then Unsat (p2,d2,g2) else
                       Unsat (Beta(sf,p1,p2),
                              add sf (join (remove_all c1 d1)
                                           (remove_all c2 d2)),
                              join g1 g2)
                   | r -> r)
              | r -> r)
         | Needspace cs ->
             if defined label (true,Space) then
               (if cs = []
                then saturate globals path met (add sf label) idle rest
                else
                  (match saturate globals path met (add sf label) idle
                                  (cs @ rest) with
                     Unsat(p,d,g) ->
                       if uses cs d
                       then Unsat (Alpha(sf,p),
                                   add (true,Space)
                                     (add sf (remove_all cs d)),
                                   g)
                       else Unsat (p,d,g)
                   | r -> r))
             else if defined label (false,Space) then
               saturate globals path met (add sf label) idle rest
             else
               (match saturate globals path met label idle
                               ((true,Space) :: sf :: rest) with
                  Unsat(p1,d1,g1) ->
                    if not (defined d1 (true,Space)) then Unsat (p1,d1,g1)
                    else
                    (match saturate globals path met label idle
                                    ((false,Space) :: sf :: rest) with
                       Unsat(p2,d2,g2) ->
                         if not (defined d2 (false,Space))
                         then Unsat (p2,d2,g2)
                         else
                           Unsat (Splitspace(p1,p2),
                                  join (undefine (true,Space) d1)
                                       (undefine (false,Space) d2),
                                  join g1 g2)
                     | r -> r)
                | r -> r))

and modal (globals : sfm list) (path : (int * sfm set) list)
          (met : sfm -> bool) (label : sfm set) (idle : sfm list) : result =
  let node = new_node label in
  if not (defined label (true,Space)) then Sat (node.nid, max_int) else
  (* The facts in order: the order in which demands are tried matters. *)
  let facts = dom label in
  let boxes =
    rev_itlist (fun sf acc ->
                 match sf with (true, Interior b) -> b :: acc | _ -> acc)
               facts [] in
  let dias =
    rev_itlist (fun sf acc ->
                 match sf with (false, Closure d) -> d :: acc | _ -> acc)
               facts [] in
  let demands =
    rev_itlist (fun sf acc ->
                 match sf with
                   (true, Closure _) -> sf :: acc
                 | (false, Interior _) ->
                     if mem sf idle then acc else sf :: acc
                 | _ -> acc)
               facts [] in
  let path' = (node.nid,label) :: path in
  let height = !pending_count in
  let rec go ds low =
    match ds with
      [] -> Sat (node.nid, low)
    | dem :: rest ->
        if met dem then go rest low else
        let init = successor_facts dem boxes dias globals in
        (match blocker path' init with
           Some(id,depth) ->
             node.nsucc <- id :: node.nsucc;
             go rest (min low depth)
         | None ->
             (match solve globals path' init with
                Unsat(p,d,g) ->
                  (* Keep only the inherited facts that were used. *)
                  let boxes' =
                    filter (fun b -> defined d (true, Interior b)) boxes in
                  let dias' =
                    filter
                      (fun c -> defined d (false, Closure c) &&
                                not (mem (false, Closure c) globals))
                      dias in
                  let deps =
                    add dem
                      (add (true,Space)
                         (add_all
                            (map (fun b -> (true, Interior b)) boxes' @
                             map (fun c -> (false, Closure c)) dias')
                            undefined)) in
                  (* This node is abandoned, and with it what depends on it. *)
                  pending_drop height;
                  Unsat (Jump(dem,boxes',dias',p), deps, g)
              | Sat(id,l) ->
                  node.nsucc <- id :: node.nsucc;
                  go rest (min low l))) in
  go demands max_int

(* Here the third component of the result is the set of all global facts     *)
(* used at this point or further away.                                       *)

and solve (globals : sfm list) (path : (int * sfm set) list) (init : sfm list)
    : result =
  let facts = setify init in
  let key = (hashed facts, globals) in
  match tryapplyd !cache key Unknown with
    Refuted(p,d,g) -> Unsat (p,d,g)
  | Model id -> Sat (id, max_int)
  | Provisional e -> Sat (e.pnode, e.plow)
  | Unknown ->
    let height = !pending_count in
    let depth = length path in
    (match saturate globals path (fun _ -> false) undefined [] facts with
       Unsat(p,d,g) ->
         let g' = add_all (filter (defined d) globals) g in
         pending_drop height;
         cache := (key |-> Refuted(p,d,g')) !cache;
         Unsat (p,d,g')
     | Sat(id,low) ->
         if low >= depth then
           (* The node refers back to none of its ancestors, so it is a    *)
           (* model of its facts in any context, and so is every node      *)
           (* found on the way.                                            *)
           (pending_keep height;
            cache := (key |-> Model id) !cache)
         else
           (* What depended on this node now depends on what it does. *)
           (let rec relink k l =
              match l with
                e :: rest when k > 0 ->
                  (if e.plow >= depth then e.plow <- low);
                  relink (k - 1) rest
              | _ -> () in
            relink (!pending_count - height) !pending;
            let e = { pkey = key; pnode = id; plow = low } in
            pending := e :: !pending; incr pending_count;
            cache := (key |-> Provisional e) !cache);
         Sat (id,low))

(* ------------------------------------------------------------------------- *)
(* Finite counter-models.  The points are 0..size-1.  inspace.(i) says       *)
(* whether point i is in the space.  rel.(i).(j) says that j is in every     *)
(* open set containing i (equivalently, i is in the closure of {j}); it is   *)
(* a preorder on the points of the space, and the open sets are exactly      *)
(* the subsets of the space closed under it.                                 *)
(* ------------------------------------------------------------------------- *)

type cmodel =
  { size : int;
    inspace : bool array;
    rel : bool array array;
    vars : (string * bool array) list;
    named : (string * int) list;
    props : (string * bool) list;
    cprops : (fm * bool) list;
    (* How the model came out of the search (empty for other models): the  *)
    (* root nodes, a search node for each point, and the global facts.     *)
    mroots : (string option * int) list;
    mnode : int array;
    mglobals : sfm list;
    (* The values of compound terms that have been worked out.             *)
    mvalues : (fm, bool array) func ref }

(* The value of a term at every point.  Those of compound terms are kept     *)
(* with the model, so that no term is evaluated twice in the same model;     *)
(* otherwise the work grows exponentially with the nesting of interiors      *)
(* and closures.                                                             *)

let rec eval_all (m : cmodel) (f : fm) : bool array =
  match f with
    Var v -> (try assoc v m.vars with Failure _ -> Array.make m.size false)
  | Empty -> Array.make m.size false
  | Univ -> Array.make m.size true
  | Space -> m.inspace
  | _ ->
      try apply !(m.mvalues) f with Failure _ ->
        let each g = Array.init m.size g in
        let value =
          (match f with
             Union(a,b) ->
               let x = eval_all m a and y = eval_all m b in
               each (fun i -> x.(i) || y.(i))
           | Inter(a,b) ->
               let x = eval_all m a and y = eval_all m b in
               each (fun i -> x.(i) && y.(i))
           | Diff(a,b) ->
               let x = eval_all m a and y = eval_all m b in
               each (fun i -> x.(i) && not y.(i))
           | Interior a ->
               let x = eval_all m a in
               each (fun i ->
                       m.inspace.(i) &&
                       (let ok = ref true in
                        for j = 0 to m.size - 1 do
                          if m.rel.(i).(j) && not x.(j) then ok := false
                        done;
                        !ok))
           | Closure a ->
               let x = eval_all m a in
               each (fun i ->
                       m.inspace.(i) &&
                       (let ok = ref false in
                        for j = 0 to m.size - 1 do
                          if m.rel.(i).(j) && x.(j) then ok := true
                        done;
                        !ok))
           | Frontier a ->
               let x = eval_all m (Closure a)
               and y = eval_all m (Interior a) in
               each (fun i -> x.(i) && not y.(i))
           | _ -> failwith "eval_all") in
        m.mvalues := (f |-> value) !(m.mvalues);
        value

let eval_fm (m : cmodel) (i : int) (f : fm) : bool = (eval_all m f).(i)

(* Connectedness in a finite model: the set must lie in the space, and it    *)
(* must be connected as a graph when two points are joined whenever one      *)
(* is in the closure of the other.                                           *)

let connected_in_model (m : cmodel) (f : fm) : bool =
  let ins = eval_all m f in
  let ok = ref true in
  for i = 0 to m.size - 1 do
    if ins.(i) && not m.inspace.(i) then ok := false
  done;
  if not !ok then false else
  let start = ref (-1) in
  for i = m.size - 1 downto 0 do
    if ins.(i) then start := i
  done;
  if !start < 0 then true else
  let seen = Array.make m.size false in
  let rec visit i =
    if not seen.(i) then
      (seen.(i) <- true;
       for j = 0 to m.size - 1 do
         if ins.(j) && (m.rel.(i).(j) || m.rel.(j).(i)) then visit j
       done) in
  visit !start;
  let all = ref true in
  for i = 0 to m.size - 1 do
    if ins.(i) && not seen.(i) then all := false
  done;
  !all

let rec eval_stmt (m : cmodel) (s : stmt) : bool =
  match s with
    Tt -> true
  | Ff -> false
  | Conn f -> connected_in_model m f
  | Emp f ->
      let ins = eval_all m f in
      let ok = ref true in
      for i = 0 to m.size - 1 do
        if ins.(i) then ok := false
      done;
      !ok
  | Mem(x,f) -> eval_fm m (assoc x m.named) f
  | Prop p -> assocd p m.props false
  | Cprop f -> assocd f m.cprops false
  | Not a -> not (eval_stmt m a)
  | And(a,b) -> eval_stmt m a && eval_stmt m b
  | Or(a,b) -> eval_stmt m a || eval_stmt m b
  | Imp(a,b) -> not (eval_stmt m a) || eval_stmt m b
  | Iff(a,b) -> eval_stmt m a = eval_stmt m b

let rec fm_vars (f : fm) (acc : string list) : string list =
  match f with
    Var v -> insert v acc
  | Empty -> acc
  | Univ -> acc
  | Space -> acc
  | Union(a,b) -> fm_vars a (fm_vars b acc)
  | Inter(a,b) -> fm_vars a (fm_vars b acc)
  | Diff(a,b) -> fm_vars a (fm_vars b acc)
  | Interior a -> fm_vars a acc
  | Closure a -> fm_vars a acc
  | Frontier a -> fm_vars a acc

let rec stmt_vars (s : stmt) (acc : string list) : string list =
  match s with
    Tt -> acc
  | Ff -> acc
  | Emp f -> fm_vars f acc
  | Mem(_,f) -> fm_vars f acc
  | Conn f -> fm_vars f acc
  | Prop _ -> acc
  | Cprop _ -> acc
  | Not a -> stmt_vars a acc
  | And(a,b) -> stmt_vars a (stmt_vars b acc)
  | Or(a,b) -> stmt_vars a (stmt_vars b acc)
  | Imp(a,b) -> stmt_vars a (stmt_vars b acc)
  | Iff(a,b) -> stmt_vars a (stmt_vars b acc)

(* Build a model from the search nodes reachable from the given roots.       *)
(* Nodes carrying the same set of facts are merged into one point, which     *)
(* keeps the model small without affecting which terms hold where.           *)

let build_model (vars : string list) (roots : (string option * int) list)
                (props : (string * bool) list) (cprops : (fm * bool) list)
                (gl : sfm list) : cmodel =
  let by_label = ref undefined in
  let labels = ref [] in
  let reps = ref [] in
  let count = ref 0 in
  let seen = ref undefined in
  let edges = ref [] in
  let rec visit id =
    try apply !seen id with Failure _ ->
      let nd = apply !node_table id in
      let key = hashed (dom nd.nlabel) in
      let idx =
        (try apply !by_label key with Failure _ ->
           let i = !count in
           incr count;
           by_label := (key |-> i) !by_label;
           labels := nd.nlabel :: !labels;
           reps := id :: !reps;
           i) in
      seen := (id |-> idx) !seen;
      do_list (fun s -> let j = visit s in edges := (idx,j) :: !edges)
              nd.nsucc;
      idx in
  do_list (fun (_,id) -> ignore (visit id)) roots;
  let labs = Array.of_list (rev !labels) in
  let n = Array.length labs in
  let index id = apply !seen id in
  let label i = labs.(i) in
  let inspace = Array.init n (fun i -> defined (label i) (true,Space)) in
  let rel = Array.make_matrix n n false in
  for i = 0 to n - 1 do
    if inspace.(i) then rel.(i).(i) <- true
  done;
  do_list (fun (i,j) -> rel.(i).(j) <- true) !edges;
  for k = 0 to n - 1 do
    for i = 0 to n - 1 do
      for j = 0 to n - 1 do
        if rel.(i).(k) && rel.(k).(j) then rel.(i).(j) <- true
      done
    done
  done;
  { size = n;
    inspace = inspace;
    rel = rel;
    vars = map (fun v ->
                  (v, Array.init n (fun i -> defined (label i) (true, Var v))))
               vars;
    named = itlist
              (fun (nm,id) acc ->
                 match nm with Some x -> (x, index id) :: acc | None -> acc)
              roots [];
    props = props;
    cprops = cprops;
    mroots = roots;
    mnode = Array.of_list (rev !reps);
    mglobals = gl;
    mvalues = ref undefined }

(* ------------------------------------------------------------------------- *)
(* The top level.  The negated statement is analysed by a tableau over its   *)
(* propositional structure.  Along a branch some sets are known to be        *)
(* empty, and there are points to be found: one in each set known to be      *)
(* nonempty, and the named points.  A branch is refuted as soon as one of    *)
(* these points is shown to be impossible; such a refutation is a "leaf".    *)
(* Branches are tested before every case split, each leaf records only the   *)
(* facts it uses, and leaves are reused wherever they apply.                 *)
(* ------------------------------------------------------------------------- *)

type leafkind =
    Witness of fm
  | Named of string
  | Anypoint

type leaf =
  { lkind : leafkind;
    lglobals : fm list;
    lpos : fm list;
    lneg : fm list;
    lproof : proof }

(* The facts about the point of a leaf, and the atomic statements that the   *)
(* leaf shows to be jointly impossible.                                      *)

let leaf_facts (lf : leaf) : sfm list =
  let gl = map (fun t -> (false,t)) lf.lglobals in
  (match lf.lkind with
     Witness s -> [(true,s)]
   | Named _ ->
       map (fun t -> (true,t)) lf.lpos @
       map (fun t -> (false,t)) lf.lneg
   | Anypoint -> []) @ gl

let leaf_lits (lf : leaf) : (bool * stmt) list =
  map (fun t -> (true, Emp t)) lf.lglobals @
  (match lf.lkind with
     Witness s -> [(false, Emp s)]
   | Named x ->
       map (fun t -> (true, Mem(x,t))) lf.lpos @
       map (fun t -> (false, Mem(x,t))) lf.lneg
   | Anypoint -> [])

let check_leaf (lf : leaf) : unit =
  let gl = map (fun t -> (false,t)) lf.lglobals in
  check gl (add_all (leaf_facts lf) undefined) lf.lproof

(* Derivations at the top level refute a set of signed statements.           *)

type tproof =
    Tclose of stmt
  | Ttriv of bool * stmt
  | Talpha of (bool * stmt) * tproof
  | Tbeta of (bool * stmt) * tproof * tproof
  | Tleaf of leaf

type outcome = Valid of tproof | Invalid of cmodel

type texpansion =
    Tlit
  | Tdrop
  | Tcontra
  | Talph of (bool * stmt) list
  | Tbet of (bool * stmt) list * (bool * stmt) list

let texpand (sf : bool * stmt) : texpansion =
  let (sg,st) = sf in
  match st with
    Tt -> if sg then Tdrop else Tcontra
  | Ff -> if sg then Tcontra else Tdrop
  | Emp _ -> Tlit
  | Mem(_,_) -> Tlit
  | Conn _ -> Tlit
  | Prop _ -> Tlit
  | Cprop _ -> Tlit
  | Not a -> Talph [(not sg,a)]
  | And(a,b) ->
      if sg then Talph [(true,a); (true,b)]
      else Tbet([(false,a)],[(false,b)])
  | Or(a,b) ->
      if sg then Tbet([(true,a)],[(true,b)])
      else Talph [(false,a); (false,b)]
  | Imp(a,b) ->
      if sg then Tbet([(false,a)],[(true,b)])
      else Talph [(false,b); (true,a)]
  | Iff(a,b) ->
      if sg then Tbet([(true,a); (true,b)],[(false,a); (false,b)])
      else Tbet([(true,a); (false,b)],[(false,a); (true,b)])

(* Independent checker for top-level derivations.                            *)

let rec tcheck (lits : (bool * stmt) set) (p : tproof) : unit =
  let need c = if not c then failwith "tcheck: incorrect derivation" in
  match p with
    Tclose st -> need (defined lits (true,st) && defined lits (false,st))
  | Ttriv(sg,st) ->
      need (defined lits (sg,st));
      need (texpand (sg,st) = Tcontra)
  | Talpha(sf,q) ->
      need (defined lits sf);
      (match texpand sf with
         Talph cs -> tcheck (add_all cs lits) q
       | _ -> failwith "tcheck: Talpha applied to the wrong statement")
  | Tbeta(sf,q1,q2) ->
      need (defined lits sf);
      (match texpand sf with
         Tbet(c1,c2) ->
           tcheck (add_all c1 lits) q1;
           tcheck (add_all c2 lits) q2
       | _ -> failwith "tcheck: Tbeta applied to the wrong statement")
  | Tleaf lf ->
      need (forall (defined lits) (leaf_lits lf));
      check_leaf lf

(* The distinct leaves of a derivation.                                      *)

let tleaves (p : tproof) : leaf list =
  let acc = ref [] in
  let rec go q =
    match q with
      Tclose _ -> ()
    | Ttriv(_,_) -> ()
    | Talpha(_,r) -> go r
    | Tbeta(_,r1,r2) -> go r1; go r2
    | Tleaf lf ->
        if not (exists (fun l -> l == lf) !acc) then acc := lf :: !acc in
  go p;
  rev !acc

exception Countermodel of cmodel

let rec stmt_points (s : stmt) (acc : string list) : string list =
  match s with
    Tt -> acc
  | Ff -> acc
  | Emp _ -> acc
  | Mem(x,_) -> insert x acc
  | Conn _ -> acc
  | Prop _ -> acc
  | Cprop _ -> acc
  | Not a -> stmt_points a acc
  | And(a,b) -> stmt_points a (stmt_points b acc)
  | Or(a,b) -> stmt_points a (stmt_points b acc)
  | Imp(a,b) -> stmt_points a (stmt_points b acc)
  | Iff(a,b) -> stmt_points a (stmt_points b acc)

(* The basic procedure knows nothing about connectedness: a statement        *)
(* Conn t is treated as the uninterpreted proposition Cprop t.               *)

let rec conn_to_prop (s : stmt) : stmt =
  match s with
    Conn f -> Cprop f
  | Not a -> Not (conn_to_prop a)
  | And(a,b) -> And(conn_to_prop a, conn_to_prop b)
  | Or(a,b) -> Or(conn_to_prop a, conn_to_prop b)
  | Imp(a,b) -> Imp(conn_to_prop a, conn_to_prop b)
  | Iff(a,b) -> Iff(conn_to_prop a, conn_to_prop b)
  | _ -> s

let decide_within (limit : int) (s0 : stmt) : outcome =
  let s = conn_to_prop s0 in
  reset();
  work_limit := limit;
  let vars = stmt_vars s [] in
  let pnames = stmt_points s [] in
  let learned = ref [] in
  let root_cache = ref undefined in
  let root_solve gl facts =
    let key = (hashed (setify facts), gl) in
    try apply !root_cache key
    with Failure _ ->
      let r = solve gl [] facts in
      root_cache := (key |-> r) !root_cache;
      r in
  let leaf_result lf = (Tleaf lf, add_all (leaf_lits lf) undefined) in
  let learn lf = learned := lf :: !learned; leaf_result lf in
  let find_learned lits =
    try Some (find (fun lf -> forall (defined lits) (leaf_lits lf)) !learned)
    with Failure _ -> None in
  (* Try to show that the atomic statements in lits cannot all hold.  If    *)
  (* they can and final is set, produce a counter-model.                    *)
  let probe (lits : (bool * stmt) set) (final : bool) : leaf option =
    (* In order; this decides the order of the points looked for below. *)
    let lits = dom lits in
    let empties =
      rev_itlist
        (fun l acc -> match l with (true, Emp t) -> t :: acc | _ -> acc)
        lits [] in
    let gl = map (fun t -> (false,t)) empties in
    let witnesses =
      rev_itlist
        (fun l acc -> match l with (false, Emp t) -> t :: acc | _ -> acc)
        lits [] in
    let names =
      rev_itlist
        (fun l acc ->
           match l with
             (_, Mem(x,_)) -> insert x acc
           | _ -> acc)
        lits [] in
    let named_cand x =
      let pos =
        rev_itlist
          (fun l acc ->
             match l with
               (true, Mem(y,t)) -> if y = x then t :: acc else acc
             | _ -> acc)
          lits [] in
      let neg =
        rev_itlist
          (fun l acc ->
             match l with
               (false, Mem(y,t)) -> if y = x then t :: acc else acc
             | _ -> acc)
          lits [] in
      (Named x, pos, neg) in
    let cands =
      map (fun t -> (Witness t, [], [])) witnesses @
      map named_cand names in
    (* There is at least one point in any case. *)
    let cands = if cands = [] then [(Anypoint, [], [])] else cands in
    let rec attempt cs roots =
      match cs with
        [] ->
          if not final then None else
          let props =
            rev_itlist
              (fun l acc ->
                 match l with (sg, Prop p) -> (p,sg) :: acc | _ -> acc)
              lits [] in
          let cprops =
            rev_itlist
              (fun l acc ->
                 match l with (sg, Cprop f) -> (f,sg) :: acc | _ -> acc)
              lits [] in
          raise (Countermodel
                   (build_model vars (rev roots) props cprops gl))
      | (kind,pos,neg) :: rest ->
          let facts =
            (match kind with
               Witness t -> [(true,t)]
             | Named _ ->
                 map (fun t -> (true,t)) pos @
                 map (fun t -> (false,t)) neg
             | Anypoint -> []) @ gl in
          (match root_solve gl facts with
             Unsat(p,d,g) ->
               (* Keep only what the refutation uses. *)
               let used = filter (fun t -> defined g (false,t)) empties in
               let pos' = filter (fun t -> defined d (true,t)) pos in
               let neg' = filter (fun t -> defined d (false,t)) neg in
               let kind' =
                 (match kind with
                    Witness t -> if defined d (true,t) then kind else Anypoint
                  | Named _ ->
                      if pos' = [] && neg' = [] then Anypoint else kind
                  | Anypoint -> Anypoint) in
               Some { lkind = kind'; lglobals = used; lpos = pos';
                      lneg = neg'; lproof = p }
           | Sat(id,_) ->
               let nm = (match kind with Named x -> Some x | _ -> None) in
               attempt rest ((nm,id) :: roots)) in
    attempt cands [] in
  let splits sf = (match texpand sf with Tbet(_,_) -> true | _ -> false) in
  (* fresh says whether atomic statements have been added since the last    *)
  (* unsuccessful test of the branch.                                       *)
  let rec ttab (lits : (bool * stmt) set) (todo : (bool * stmt) list)
               (fresh : bool) : tproof * (bool * stmt) set =
    match todo with
      [] ->
        (match probe lits true with
           Some lf -> learn lf
         | None -> failwith "decide: internal error (probe)")
    | first :: others ->
        (* Prefer rules that do not branch. *)
        let (sf,rest) =
          (try remove (fun x -> not (splits x)) todo
           with Failure _ -> (first,others)) in
        let (sg,st) = sf in
        if defined lits sf then ttab lits rest fresh else
        (match texpand sf with
           Tdrop -> ttab lits rest fresh
         | Tcontra -> (Ttriv(sg,st), add sf undefined)
         | Tlit ->
             if defined lits (not sg,st) then
               (Tclose st, add (true,st) (add (false,st) undefined))
             else
               let lits' = add sf lits in
               (match find_learned lits' with
                  Some lf -> leaf_result lf
                | None -> ttab lits' rest true)
         | Talph cs ->
             let (p,d) = ttab (add sf lits) (cs @ rest) fresh in
             if uses cs d
             then (Talpha(sf,p), add sf (remove_all cs d))
             else (p,d)
         | Tbet(c1,c2) ->
             (match (if fresh then probe lits false else None) with
                Some lf -> learn lf
              | None ->
                  let lits' = add sf lits in
                  let (p1,d1) = ttab lits' (c1 @ rest) false in
                  if not (uses c1 d1) then (p1,d1) else
                  let (p2,d2) = ttab lits' (c2 @ rest) false in
                  if not (uses c2 d2) then (p2,d2) else
                  (Tbeta(sf,p1,p2),
                   add sf (join (remove_all c1 d1)
                                (remove_all c2 d2))))) in
  try
    let (p,_) = ttab undefined [(false,s)] true in
    tcheck (add (false,s) undefined) p;
    Valid p
  with Countermodel m0 ->
    (* A named point that plays no part in the case found can be anywhere. *)
    let m =
      { m0 with named =
          rev_itlist
            (fun x acc -> if can (assoc x) acc then acc else (x,0) :: acc)
            pnames m0.named } in
    if eval_stmt m s then
      failwith "decide: internal error (the counter-model does not work)"
    else Invalid m

(* ------------------------------------------------------------------------- *)
(* Sizes of derivations, and printing of counter-models.                     *)
(* ------------------------------------------------------------------------- *)

let rec proof_size (p : proof) : int =
  match p with
    Close _ -> 1
  | Trivempty -> 1
  | Trivuniv -> 1
  | Alpha(_,q) -> 1 + proof_size q
  | Beta(_,q1,q2) -> 1 + proof_size q1 + proof_size q2
  | Splitspace(q1,q2) -> 1 + proof_size q1 + proof_size q2
  | Jump(_,_,_,q) -> 1 + proof_size q

let rec tproof_size (p : tproof) : int =
  match p with
    Tclose _ -> 1
  | Ttriv(_,_) -> 1
  | Talpha(_,q) -> 1 + tproof_size q
  | Tbeta(_,q1,q2) -> 1 + tproof_size q1 + tproof_size q2
  | Tleaf _ -> 1

(* Printing of a counter-model.  The caller says what the space is to be     *)
(* called and how to say that a term is connected.                           *)

let print_model_with (space : string) (connected : fm -> string)
                     (m : cmodel) : unit =
  let pts l =
    "{" ^ String.concat "," (map string_of_int l) ^ "}" in
  let range = 0--(m.size - 1) in
  print_string ("  points: " ^ pts range ^ "\n");
  print_string
    ("  " ^ space ^ " = " ^ pts (filter (fun i -> m.inspace.(i)) range) ^
     "\n");
  let pairs = ref [] in
  do_list
    (fun i ->
       do_list
         (fun j ->
            if i <> j && m.rel.(i).(j) then
              pairs := (string_of_int i ^ "<=" ^ string_of_int j) :: !pairs)
         range)
    range;
  print_string
    ("  order (x<=y: x is in the closure of {y}): " ^
     (if !pairs = [] then "none" else String.concat " " (rev !pairs)) ^
     "\n");
  do_list
    (fun i ->
       if m.inspace.(i) then
         print_string
           ("    smallest open set containing " ^ string_of_int i ^ " = " ^
            pts (filter (fun j -> m.rel.(i).(j)) range) ^ "\n"))
    range;
  (* Variables introduced by the search (see decide_conn) are not shown. *)
  do_list
    (fun (v,a) ->
       if v = "" || v.[0] <> '%' then
         print_string
           ("  " ^ v ^ " = " ^ pts (filter (fun i -> a.(i)) range) ^
            "\n"))
    (rev m.vars);
  do_list
    (fun (x,i) ->
       print_string ("  point " ^ x ^ " = " ^ string_of_int i ^ "\n"))
    m.named;
  let truth (p,b) =
    print_string
      ("  " ^ p ^ " is " ^ (if b then "true" else "false") ^ "\n") in
  do_list truth m.props;
  do_list (fun (f,b) -> truth (connected f,b)) m.cprops

let print_model (m : cmodel) : unit =
  print_model_with "SPACE" (fun f -> "connected " ^ string_of_fm f) m

(* ------------------------------------------------------------------------- *)
(* Connectedness.                                                            *)
(*                                                                           *)
(* A set s is connected iff it lies in the space and, for every set b, the   *)
(* statement conn_instance s b holds: b does not split s into two nonempty   *)
(* parts whose closures do not meet inside s.                                *)
(*                                                                           *)
(* A statement with connectedness is decided by reduction to the basic       *)
(* procedure.  Each Conn s becomes a proposition q.  Where q may have to be  *)
(* false, the hypothesis "conn_instance s c ==> q" is added for a new set    *)
(* variable c, which makes c a splitting of s.  Where q may have to be       *)
(* true, hypotheses "q ==> conn_instance s b" are added for particular       *)
(* terms b, as they are needed, in rounds:                                   *)
(*                                                                           *)
(*   1. Apply the basic procedure to the statement with the hypotheses       *)
(*      added so far.  If that is valid, so is the original statement.       *)
(*      Otherwise there is a counter-model m, in which a set that should     *)
(*      be connected (its q holds) need not be.                              *)
(*   2. If every such set is connected in m, then m is a genuine             *)
(*      counter-model.  If not, collapse m by identifying the points that    *)
(*      lie in the same subterms (of the statement and of the hypotheses     *)
(*      for the variables c); if every such set is connected in the          *)
(*      collapsed model, that is a genuine counter-model.                    *)
(*   3. Otherwise add an instance that fails in m: for a subterm b if        *)
(*      there is one, and then the smallest; failing that, for a term b      *)
(*      describing one connected component of a set in the collapsed         *)
(*      model.                                                               *)
(*                                                                           *)
(* This always ends.  An instance that is added is false in m, and those     *)
(* added before are true there, so none is added twice; and only finitely    *)
(* many can arise, because the terms b of step 3 are either subterms or      *)
(* are built in a fixed way from one of the finitely many possible           *)
(* collapsed models.  Step 3 cannot fail: if no subterm gives an instance    *)
(* that is false in m, then some set that should be connected lies in the    *)
(* space and is disconnected in the collapsed model, and a component of it   *)
(* gives an instance that is false there, and so also in m, since m maps     *)
(* onto the collapsed model preserving the subterms and the order.  Step 2   *)
(* is right because collapsing preserves the truth of everything except      *)
(* connectedness, on which the statement depends monotonically: a set        *)
(* that should be connected is connected in the collapsed model, and one     *)
(* that should not be is still split there by its variable c, which is       *)
(* among the subterms.                                                       *)
(*                                                                           *)
(* So the procedure is complete.  Nothing useful is known about how long     *)
(* it can take: the bound on the number of rounds given by this argument     *)
(* is doubly exponential, and every round is a search of its own.  Two       *)
(* things keep the number of rounds small in practice.  The collapsed        *)
(* model is given as many comparable points as the subterms allow, so that   *)
(* it is as connected as possible.  And before step 3 the model m is         *)
(* repaired, by joining the pieces of a set that should be connected with    *)
(* a new point above or below them; the repaired model and its collapse      *)
(* are tried as counter-models, and instances are preferred for sets that    *)
(* could not be repaired.  The repair only saves time, and can be switched   *)
(* off (conn_repair).  Every counter-model is checked by evaluating the      *)
(* statement in it, so none of this affects correctness.                     *)
(* ------------------------------------------------------------------------- *)

let conn_instance (s : fm) (b : fm) : stmt =
  And(Emp(Diff(s,Space)),
      Or(Emp(Inter(s,b)),
         Or(Emp(Diff(s,b)),
            Not(Emp(Inter(s,Inter(Closure(Inter(s,b)),
                                  Closure(Diff(s,b)))))))))

(* The sets s with an occurrence of Conn s, with flags saying whether it     *)
(* occurs positively (it may have to be false in a counter-model) and        *)
(* negatively (it may have to be true).                                      *)

let rec conn_occ (pos : bool) (neg : bool) (s : stmt)
                 (acc : (fm * bool * bool) list) : (fm * bool * bool) list =
  match s with
    Conn f ->
      if exists (fun (g,_,_) -> g = f) acc then
        map (fun (g,p,n) -> if g = f then (g,p || pos,n || neg)
                            else (g,p,n)) acc
      else acc @ [(f,pos,neg)]
  | Not a -> conn_occ neg pos a acc
  | And(a,b) -> conn_occ pos neg b (conn_occ pos neg a acc)
  | Or(a,b) -> conn_occ pos neg b (conn_occ pos neg a acc)
  | Imp(a,b) -> conn_occ pos neg b (conn_occ neg pos a acc)
  | Iff(a,b) -> conn_occ true true b (conn_occ true true a acc)
  | _ -> acc

let rec fm_size (f : fm) : int =
  match f with
    Union(a,b) -> 1 + fm_size a + fm_size b
  | Inter(a,b) -> 1 + fm_size a + fm_size b
  | Diff(a,b) -> 1 + fm_size a + fm_size b
  | Interior a -> 1 + fm_size a
  | Closure a -> 1 + fm_size a
  | Frontier a -> 1 + fm_size a
  | _ -> 1

(* The subterms of f, added to the list acc, which is taken to contain the   *)
(* subterms of its members already.  A term that is there is not gone        *)
(* through again; otherwise a frontier, whose operand is below both its      *)
(* closure and its interior, would double the work at each nesting.          *)

let rec fm_subterms (f : fm) (acc : fm list) : fm list =
  if mem f acc then acc else
  let acc = f :: acc in
  match f with
    Union(a,b) -> fm_subterms a (fm_subterms b acc)
  | Inter(a,b) -> fm_subterms a (fm_subterms b acc)
  | Diff(a,b) -> fm_subterms a (fm_subterms b acc)
  | Interior a -> fm_subterms a acc
  | Closure a -> fm_subterms a acc
  | Frontier a -> fm_subterms (Closure a) (fm_subterms (Interior a) acc)
  | _ -> acc

let rec stmt_subterms (s : stmt) (acc : fm list) : fm list =
  match s with
    Emp f -> fm_subterms f acc
  | Mem(_,f) -> fm_subterms f acc
  | Conn f -> fm_subterms f acc
  | Not a -> stmt_subterms a acc
  | And(a,b) -> stmt_subterms a (stmt_subterms b acc)
  | Or(a,b) -> stmt_subterms a (stmt_subterms b acc)
  | Imp(a,b) -> stmt_subterms a (stmt_subterms b acc)
  | Iff(a,b) -> stmt_subterms a (stmt_subterms b acc)
  | _ -> acc

(* Collapse a model by identifying the points that lie in the same terms     *)
(* of theta (which must be closed under subterms).  One block is below       *)
(* another if it lies in no interior and outside no closure, among the       *)
(* terms of theta, that the other does not.  This is the largest relation    *)
(* for which the terms of theta keep their meaning, so it gives a set the    *)
(* best chance of being connected.  Also returns the block of each point.    *)

let quotient (m : cmodel) (theta : fm list) : cmodel * int array =
  let tbl = ref undefined in
  let blk = Array.make m.size 0 in
  let nb = ref 0 in
  let values = map (eval_all m) theta in
  for i = 0 to m.size - 1 do
    let sg = map (fun a -> a.(i)) values in
    (try blk.(i) <- apply !tbl sg
     with Failure _ ->
       tbl := (sg |-> !nb) !tbl; blk.(i) <- !nb; incr nb)
  done;
  let n = !nb in
  let rep = Array.make n 0 in
  for i = m.size - 1 downto 0 do rep.(blk.(i)) <- i done;
  let inspace = Array.init n (fun b -> m.inspace.(rep.(b))) in
  let mterms =
    filter
      (fun t -> match t with Interior _ -> true | Closure _ -> true
                           | _ -> false)
      theta in
  let value = Array.init n (fun b -> map (eval_fm m rep.(b)) mterms) in
  let rec below ts xs ys =
    match ts, xs, ys with
      Interior _ :: ts', x :: xs', y :: ys' ->
        (not x || y) && below ts' xs' ys'
    | _ :: ts', x :: xs', y :: ys' -> (x || not y) && below ts' xs' ys'
    | _, _, _ -> true in
  let rel = Array.make_matrix n n false in
  for i = 0 to n - 1 do
    for j = 0 to n - 1 do
      if inspace.(i) && inspace.(j) && below mterms value.(i) value.(j)
      then rel.(i).(j) <- true
    done
  done;
  ({ size = n;
     inspace = inspace;
     rel = rel;
     vars = map (fun (v,a) -> (v, Array.init n (fun b -> a.(rep.(b)))))
                m.vars;
     named = map (fun (x,i) -> (x, blk.(i))) m.named;
     props = m.props;
     cprops = m.cprops;
     mroots = [];
     mnode = [| |];
     mglobals = [];
     mvalues = ref undefined }, blk)

(* A counter-model is presented in as small a form as these two steps        *)
(* give: collapsing it, and leaving out points one at a time, as long as     *)
(* it remains a counter-model (keep) and the named points remain.            *)

let without (m : cmodel) (k : int) : cmodel =
  let old = Array.init (m.size - 1) (fun i -> if i < k then i else i + 1) in
  let n = m.size - 1 in
  { size = n;
    inspace = Array.init n (fun i -> m.inspace.(old.(i)));
    rel = Array.init n
            (fun i -> Array.init n (fun j -> m.rel.(old.(i)).(old.(j))));
    vars = map (fun (v,a) -> (v, Array.init n (fun i -> a.(old.(i)))))
               m.vars;
    named = map (fun (x,i) -> (x, if i < k then i else i - 1)) m.named;
    props = m.props;
    cprops = m.cprops;
    mroots = [];
    mnode = [| |];
    mglobals = [];
    mvalues = ref undefined }

let rec smaller (keep : cmodel -> bool) (thetas : fm list list)
                (m : cmodel) : cmodel =
  let collapse theta md =
    let (q,_) = quotient md theta in
    if q.size < md.size && keep q then q else md in
  let m1 = rev_itlist collapse thetas m in
  let rec prune md k =
    if k < 0 then md
    else if md.size > 1 &&
            not (exists (fun (_,i) -> i = k) md.named) &&
            keep (without md k)
    then prune (without md k) (k - 1)
    else prune md (k - 1) in
  let m2 = prune m1 (m1.size - 1) in
  if m2.size < m.size then smaller keep thetas m2 else m2

let sorted_subterms (ss : stmt list) : fm list =
  sort (increasing (fun a -> (fm_size a, a))) (itlist stmt_subterms ss [Space])

(* The basic procedure.                                                      *)

let decide (s0 : stmt) : outcome =
  work := 0;
  match decide_within 0 s0 with
    Invalid m ->
      let s = conn_to_prop s0 in
      Invalid
       (smaller (fun q -> not (eval_stmt q s)) [sorted_subterms [s0]] m)
  | v -> v

(* In a collapsed model where f is not connected, a term (over theta) for    *)
(* one connected component of f.                                             *)

let separating_term (q : cmodel) (theta : fm list) (f : fm) : fm =
  let n = q.size in
  let ins = Array.init n (fun b -> eval_fm q b f) in
  let start = ref (-1) in
  for b = n - 1 downto 0 do
    if ins.(b) then start := b
  done;
  let comp = Array.make n false in
  let rec visit b =
    if not comp.(b) then
      (comp.(b) <- true;
       for c = 0 to n - 1 do
         if ins.(c) && (q.rel.(b).(c) || q.rel.(c).(b)) then visit c
       done) in
  if !start >= 0 then visit !start;
  (* A small set of terms telling all the blocks apart. *)
  let kept = ref [] in
  let classes () =
    length (setify (map (fun b -> map (fun t -> eval_fm q b t) !kept)
                        (0--(n - 1)))) in
  do_list
    (fun t ->
       let before = classes () in
       if before < n then
         (kept := t :: !kept;
          if classes () = before then kept := tl !kept))
    theta;
  let block_term b =
    itlist
      (fun t acc ->
         let lit = if eval_fm q b t then t else Diff(Univ,t) in
         match acc with
           None -> Some lit
         | Some a -> Some (Inter(a,lit)))
      !kept None in
  let res = ref None in
  for b = 0 to n - 1 do
    if comp.(b) then
      (match block_term b, !res with
         Some t, None -> res := Some t
       | Some t, Some u -> res := Some (Union(u,t))
       | None, _ -> ())
  done;
  match !res with
    Some t -> t
  | None -> failwith "separating_term"

(* Repairing a counter-model.  If the set f should be connected but is not,  *)
(* try to add a point of f that is comparable with a point of one component  *)
(* and with a point of another.  A new point above both (that is, in every   *)
(* open set containing either) must satisfy whatever the search has          *)
(* established on a neighbourhood of a point below it.  A new point below    *)
(* both must lie outside every interior that either of them lies outside,    *)
(* and inside every closure that either lies inside; its demands for         *)
(* nearby points of those kinds are then met by the two points.  Either      *)
(* way the search for the point is an ordinary node search, and the          *)
(* enlarged model still satisfies everything the search had established      *)
(* (the result is checked by evaluation anyway before it is used).           *)

let repair (m : cmodel) (f : fm) : cmodel =
  let vars = map fst m.vars in
  let terms =
    filter
      (fun t -> match t with Interior _ -> true | Closure _ -> true
                           | _ -> false)
      (itlist (fun (_,t) acc -> fm_subterms t acc) m.mglobals
              (fm_subterms f [])) in
  let failed = ref [] in
  let rec fix md tries =
    if tries = 0 || md.mroots = [] || connected_in_model md f then md else
    let n = md.size in
    let ins = Array.init n (fun i -> eval_fm md i f) in
    let ok = ref true in
    for i = 0 to n - 1 do
      if ins.(i) && not md.inspace.(i) then ok := false
    done;
    if not !ok then md else
    (* The component of the first point of f. *)
    let comp = Array.make n false in
    let rec visit i =
      if not comp.(i) then
        (comp.(i) <- true;
         for j = 0 to n - 1 do
           if ins.(j) && (md.rel.(i).(j) || md.rel.(j).(i)) then visit j
         done) in
    let start = ref (-1) in
    for i = n - 1 downto 0 do
      if ins.(i) then start := i
    done;
    visit !start;
    let node i = apply !node_table md.mnode.(i) in
    (* What holds on a neighbourhood of the point i or of a point below it. *)
    let carried i =
      let acc = ref [] in
      for k = 0 to n - 1 do
        if md.rel.(k).(i) then
          do_list
            (fun sf ->
               match sf with
                 (true, Interior _) -> acc := sf :: !acc
               | (false, Closure _) -> acc := sf :: !acc
               | _ -> ())
            (dom (node k).nlabel)
      done;
      !acc in
    let try_above a b =
      let init =
        (true,f) :: (true,Space) :: (carried a @ carried b @ md.mglobals) in
      match solve md.mglobals [] init with
        Sat(id,_) ->
          (node a).nsucc <- id :: (node a).nsucc;
          (node b).nsucc <- id :: (node b).nsucc;
          Some md.mroots
      | Unsat(_,_,_) -> None in
    let try_below a b =
      let forced =
        rev_itlist
          (fun t acc ->
             match t with
               Interior _ ->
                 if eval_fm md a t && eval_fm md b t then acc
                 else (false,t) :: acc
             | _ ->
                 if eval_fm md a t || eval_fm md b t then (true,t) :: acc
                 else acc)
          terms [] in
      let init = setify ((true,f) :: (true,Space) :: (forced @ md.mglobals)) in
      if mem init !failed then None else
      match saturate md.mglobals [] (fun d -> mem d forced)
                     undefined [] init with
        Sat(id,_) ->
          pending_keep 0;
          let nd = apply !node_table id in
          nd.nsucc <- md.mnode.(a) :: md.mnode.(b) :: nd.nsucc;
          Some (md.mroots @ [(None,id)])
      | Unsat(_,_,_) -> failed := init :: !failed; None in
    let found = ref None in
    let each attempt =
      for a = 0 to n - 1 do
        for b = 0 to n - 1 do
          if !found = None && ins.(a) && comp.(a) && ins.(b) && not comp.(b)
          then found := attempt a b
        done
      done in
    each try_above;
    each try_below;
    match !found with
      None -> md
    | Some roots ->
        fix (build_model vars roots md.props md.cprops md.mglobals)
            (tries - 1) in
  let m' = fix m 40 in
  { m' with named = m'.named @
                    filter (fun (x,_) -> not (can (assoc x) m'.named))
                           m.named }

(* Result: the derivation for the final statement, the instances (s,b) of    *)
(* connectedness that were used, and the sets s that were split by a new     *)
(* variable (with its name); or a counter-model; or nothing, if the search   *)
(* was abandoned.                                                            *)

type conn_outcome =
    Cvalid of tproof * (fm * fm) list * (fm * string) list
  | Cinvalid of cmodel
  | Cunknown

let conn_rounds = ref 0

(* Optional limits on the search, both off (0) by default: on the number     *)
(* of rounds, and on the work done after the first round (see "work"         *)
(* above).  The first round is the basic procedure applied to the            *)
(* statement with connectedness uninterpreted, and is never cut short.       *)
(* Beyond a limit the outcome is Cunknown.                                   *)

let conn_max_rounds = ref 0
let conn_work_limit = ref 0

(* Whether candidate counter-models are repaired.                            *)

let conn_repair = ref true

let decide_conn (s0 : stmt) : conn_outcome =
  let occ = conn_occ true false s0 [] in
  conn_rounds := 0;
  if occ = [] then
    (match decide s0 with
       Valid p -> Cvalid(p,[],[])
     | Invalid m -> Cinvalid m)
  else
  let sq = conn_to_prop s0 in
  let pnames = stmt_points s0 [] in
  (* New variables, with names that the statement does not use. *)
  let used = stmt_vars s0 [] in
  let counter = ref 0 in
  let rec fresh () =
    incr counter;
    let c = "%c" ^ string_of_int !counter in
    if mem c used then fresh () else c in
  let intros =
    itlist (fun (f,pos,_) acc -> if pos then (f, fresh ()) :: acc else acc)
           occ [] in
  let h1s =
    map (fun (f,c) -> Imp(conn_instance f (Var c), Cprop f)) intros in
  let theta = sorted_subterms (s0 :: h1s) in
  let insts = ref [] in
  let current () =
    let hyps =
      h1s @
      map (fun (f,b) -> Imp(Cprop f, conn_instance f b)) (rev !insts) in
    itlist (fun h acc -> Imp(h,acc)) hyps sq in
  let complete m =
    { m with named =
        rev_itlist
          (fun x acc -> if can (assoc x) acc then acc else (x,0) :: acc)
          pnames m.named } in
  let finish m =
    let m = complete m in
    if eval_stmt m s0 then
      failwith "decide_conn: internal error (the counter-model does not work)"
    else
      (* Collapse it, by the terms of the statement alone if possible. *)
      let keep q = not (eval_stmt q s0) in
      let m = smaller keep [sorted_subterms [s0]; theta] m in
      (* Record which of the sets really are connected in the model. *)
      Cinvalid
        { m with cprops =
            map (fun (f,_,_) -> (f, connected_in_model m f)) occ } in
  let limit = ref 0 in
  let rec loop () =
    incr conn_rounds;
    if !conn_max_rounds > 0 && !conn_rounds > !conn_max_rounds
    then Cunknown else
    match decide_within !limit (current ()) with
      Valid p -> Cvalid(p, rev !insts, intros)
    | Invalid m ->
        if !conn_rounds = 1 && !conn_work_limit > 0 then
          (limit := !work + !conn_work_limit; work_limit := !limit);
        let holds f = assocd f m.cprops false in
        let bad md =
          filter
            (fun (f,_,neg) -> neg && holds f && not (connected_in_model md f))
            occ in
        let works md = bad md = [] && not (eval_stmt (complete md) s0) in
        if bad m = [] then finish m else
        (* The collapsed model. *)
        let (q,_) = quotient m theta in
        if works q then finish q else
        (* The repaired model (repaired twice, as repairing one set can     *)
        (* add points to another), and its collapse.                        *)
        let mend md =
          rev_itlist
            (fun (f,_,neg) md ->
               if neg && holds f then repair md f else md)
            occ md in
        let m1 = if !conn_repair then mend (mend m) else m in
        if works m1 then finish m1 else
        let q1 = if !conn_repair then fst (quotient m1 theta) else q in
        if works q1 then finish q1 else
        (* Otherwise add an instance of connectedness that fails in m:      *)
        (* preferably one for a set that could not be repaired, with the    *)
        (* smallest possible term.                                          *)
        let fails g b = not (eval_stmt m (conn_instance g b)) in
        let smallest sets =
          rev_itlist
            (fun (g,_,_) best ->
               match filter (fails g) theta with
                 [] -> best
               | b :: _ ->
                   (match best with
                      Some(_,b') when fm_size b' <= fm_size b -> best
                    | _ -> Some(g,b)))
            sets None in
        let hard = intersect (bad m1) (bad m) in
        (match smallest hard with
           Some(g,b) -> insts := (g,b) :: !insts; loop ()
         | None ->
             (match smallest (bad m) with
                Some(g,b) -> insts := (g,b) :: !insts; loop ()
              | None ->
                  (match bad q with
                     [] ->
                       failwith "decide_conn: internal error (collapsed model)"
                   | (g,_,_) :: _ ->
                       let b = separating_term q theta g in
                       if not (fails g b) then
                         failwith "decide_conn: internal error (instance)"
                       else (insts := (g,b) :: !insts; loop ())))) in
  work := 0;
  let result = (try loop () with Giveup -> Cunknown) in
  work_limit := 0;
  result

end;;

(* ========================================================================= *)
(* The proof procedure in HOL Light.                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* One-step expansions of membership in a compound set.                      *)
(* ------------------------------------------------------------------------- *)

let TOPDEC_IN_FRONTIER = prove
 (`!top s x:A. x IN top frontier_of s <=>
               x IN top closure_of s /\ ~(x IN top interior_of s)`,
  REWRITE_TAC[frontier_of; IN_DIFF]);;

let TOPDEC_NOT_IN_UNION = prove
 (`!s t x:A. ~(x IN s UNION t) <=> ~(x IN s) /\ ~(x IN t)`,
  REWRITE_TAC[IN_UNION; DE_MORGAN_THM]);;

let TOPDEC_NOT_IN_INTER = prove
 (`!s t x:A. ~(x IN s INTER t) <=> ~(x IN s) \/ ~(x IN t)`,
  REWRITE_TAC[IN_INTER; DE_MORGAN_THM]);;

let TOPDEC_NOT_IN_DIFF = prove
 (`!s t x:A. ~(x IN s DIFF t) <=> ~(x IN s) \/ x IN t`,
  REWRITE_TAC[IN_DIFF; DE_MORGAN_THM]);;

let TOPDEC_NOT_IN_FRONTIER = prove
 (`!top s x:A. ~(x IN top frontier_of s) <=>
               ~(x IN top closure_of s) \/ x IN top interior_of s`,
  REWRITE_TAC[frontier_of; IN_DIFF; DE_MORGAN_THM]);;

let TOPDEC_IN_INTERIOR_IMP = prove
 (`!top s x:A. x IN top interior_of s ==> x IN topspace top /\ x IN s`,
  MESON_TAC[SUBSET; INTERIOR_OF_SUBSET; INTERIOR_OF_SUBSET_TOPSPACE]);;

let TOPDEC_IN_CLOSURE_IMP = prove
 (`!top s x:A. x IN top closure_of s ==> x IN topspace top`,
  MESON_TAC[SUBSET; CLOSURE_OF_SUBSET_TOPSPACE]);;

let TOPDEC_NOT_IN_CLOSURE_IMP = prove
 (`!top s x:A.
        x IN topspace top ==> ~(x IN top closure_of s) ==> ~(x IN s)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`top:A topology`; `s:A->bool`] CLOSURE_OF_SUBSET_INTER) THEN
  SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two lemmas with topological content, and the lemmas that pack the     *)
(* facts holding on a neighbourhood of a point into one interior.            *)
(* ------------------------------------------------------------------------- *)

let TOPDEC_JUMP_INT = prove
 (`!top b a.
        (!y:A. y IN top interior_of b ==> y IN a)
        ==> !x. x IN top interior_of b ==> x IN top interior_of a`,
  REWRITE_TAC[GSYM SUBSET] THEN
  MESON_TAC[INTERIOR_OF_MAXIMAL; OPEN_IN_INTERIOR_OF]);;

let TOPDEC_JUMP_CL = prove
 (`!top b a.
        (!y:A. y IN top interior_of b ==> ~(y IN a))
        ==> !x. x IN top interior_of b ==> ~(x IN top closure_of a)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`top:A topology`; `top interior_of (b:A->bool)`;
                 `a:A->bool`] OPEN_IN_INTER_CLOSURE_OF_EQ_EMPTY) THEN
  REWRITE_TAC[OPEN_IN_INTERIOR_OF] THEN SET_TAC[]);;

let TOPDEC_INT_INTER = prove
 (`!top s t x:A.
        x IN top interior_of (s INTER t) <=>
        x IN top interior_of s /\ x IN top interior_of t`,
  REWRITE_TAC[INTERIOR_OF_INTER; IN_INTER]);;

let TOPDEC_INT_COMPL = prove
 (`!top d x:A.
        x IN top interior_of (topspace top DIFF d) <=>
        x IN topspace top /\ ~(x IN top closure_of d)`,
  REWRITE_TAC[INTERIOR_OF_COMPLEMENT; IN_DIFF]);;

let TOPDEC_INT_SPACE = prove
 (`!top x:A. x IN top interior_of (topspace top) <=> x IN topspace top`,
  REWRITE_TAC[INTERIOR_OF_TOPSPACE]);;

(* ------------------------------------------------------------------------- *)
(* Each atomic statement says that some set is empty.                        *)
(* ------------------------------------------------------------------------- *)

let TOPDEC_SUBSET_EMP = prove
 (`!s t:A->bool. s SUBSET t <=> !x. ~(x IN s DIFF t)`,
  SET_TAC[]);;

let TOPDEC_EQ_EMP = prove
 (`!s t:A->bool. s = t <=> !x. ~(x IN (s DIFF t) UNION (t DIFF s))`,
  SET_TAC[]);;

let TOPDEC_EMPTY_EMP = prove
 (`!s:A->bool. s = {} <=> !x. ~(x IN s)`,
  SET_TAC[]);;

let TOPDEC_EMPTY_EMP_ALT = prove
 (`!s:A->bool. {} = s <=> !x. ~(x IN s)`,
  SET_TAC[]);;

let TOPDEC_DISJOINT_EMP = prove
 (`!s t:A->bool. DISJOINT s t <=> !x. ~(x IN s INTER t)`,
  SET_TAC[]);;

let TOPDEC_OPEN_EMP = prove
 (`!top s:A->bool.
        open_in top s <=> !x. ~(x IN s DIFF top interior_of s)`,
  REWRITE_TAC[GSYM SUBSET_INTERIOR_OF_EQ] THEN SET_TAC[]);;

let TOPDEC_CLOSED_EMP = prove
 (`!top s:A->bool.
        closed_in top s <=>
        !x. ~(x IN (s DIFF topspace top) UNION (top closure_of s DIFF s))`,
  REWRITE_TAC[GSYM CLOSURE_OF_SUBSET_EQ] THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Propositional expansions used at the top level.                           *)
(* ------------------------------------------------------------------------- *)

let TOPDEC_PROP_EQS = map TAUT
 [`~ ~p <=> p`;
  `~(p /\ q) <=> ~p \/ ~q`;
  `~(p \/ q) <=> ~p /\ ~q`;
  `(p ==> q) <=> ~p \/ q`;
  `~(p ==> q) <=> ~q /\ p`;
  `(p <=> q) <=> p /\ q \/ ~p /\ ~q`;
  `~(p <=> q) <=> p /\ ~q \/ ~p /\ q`];;

(* ------------------------------------------------------------------------- *)
(* The procedure without connectedness.                                      *)
(* ------------------------------------------------------------------------- *)

(* Whether to print the sizes of derivations, the instances of               *)
(* connectedness used, and the witnesses and instances found by the search.  *)

let topdec_verbose = ref false;;

(* Whether to print a counter-model when a statement is not valid.           *)

let topdec_show_countermodel = ref true;;

(* Times (in seconds) that the last run of TOPDEC_BASIC_RULE spent in the    *)
(* search and in replaying the derivation.  (The search for instances of     *)
(* connectedness comes before that run and is not included.)                 *)

let topdec_times = ref (0.0,0.0);;

(* The topologies that a statement applies the operations understood to.     *)
(* A statement is about one topology.  If it mentions several, each in turn  *)
(* is tried as that one (topdec_top), the others being left uninterpreted.   *)

let topdec_tops =
  let is_topop tm =
    match tm with
      Comb(Const("open_in",_),_) -> true
    | Comb(Const("closed_in",_),_) -> true
    | Comb(Const("closure_of",_),_) -> true
    | Comb(Const("interior_of",_),_) -> true
    | Comb(Const("frontier_of",_),_) -> true
    | Comb(Const("topspace",_),_) -> true
    | Comb(Const("connected_in",_),_) -> true
    | _ -> false in
  fun body -> setify (map rand (find_terms is_topop body));;

let topdec_top = ref (None : term option);;

(* topdec_context finds the topology in a term and returns the translation   *)
(* functions between HOL terms and Topdec terms, sharing tables of the       *)
(* terms that are treated as variables.                                      *)

let topdec_context =
  (* The type of the points, for a constant that is about sets. *)
  let set_consts = ["SUBSET"; "DISJOINT"; "UNION"; "INTER"; "DIFF"; "="] in
  let point_types tm =
    try (match tm with
           Const("IN",ty) -> [hd(snd(dest_type ty))]
         | Const("EMPTY",ty) -> [hd(snd(dest_type ty))]
         | Const("UNIV",ty) -> [hd(snd(dest_type ty))]
         | Const(c,ty) when mem c set_consts ->
             (match dest_type(hd(snd(dest_type ty))) with
                ("fun",[d;r]) when r = bool_ty -> [d]
              | _ -> [])
         | _ -> [])
    with Failure _ -> [] in
  fun body ->
    let top =
      match topdec_tops body with
        t :: rest ->
          (match !topdec_top with
             Some u when exists (aconv u) (t :: rest) -> u
           | _ -> t)
      | [] ->
          (* Nothing topological is understood, so any topology will do. *)
          let ety =
            (match find_terms (fun tm -> point_types tm <> []) body with
               tm :: _ -> hd(point_types tm)
             | [] -> aty) in
          variant (frees body) (mk_var("top",mk_type("topology",[ety]))) in
    let ety = hd(snd(dest_type(type_of top))) in
    let setty = mk_fun_ty ety bool_ty in
    let in_tm = mk_mconst("IN",mk_fun_ty ety (mk_fun_ty setty bool_ty)) in
    let binop_ty = mk_fun_ty setty (mk_fun_ty setty setty) in
    let union_tm = mk_mconst("UNION",binop_ty)
    and inter_tm = mk_mconst("INTER",binop_ty)
    and diff_tm = mk_mconst("DIFF",binop_ty)
    and empty_tm = mk_mconst("EMPTY",setty)
    and univ_tm = mk_mconst("UNIV",setty) in
    let topop_ty = mk_fun_ty (type_of top) (mk_fun_ty setty setty) in
    let interior_tm = mk_comb(mk_mconst("interior_of",topop_ty),top)
    and closure_tm = mk_comb(mk_mconst("closure_of",topop_ty),top)
    and frontier_tm = mk_comb(mk_mconst("frontier_of",topop_ty),top)
    and space_tm =
      mk_comb(mk_mconst("topspace",mk_fun_ty (type_of top) setty),top) in
    let mk_in x s = mk_comb(mk_comb(in_tm,x),s) in
    let mk_bin op a b = mk_comb(mk_comb(op,a),b) in
    let setvars = ref ([]:(term*string)list)
    and points = ref ([]:(term*string)list)
    and props = ref ([]:(term*string)list) in
    let name_in table tm =
      try assoc tm !table with Failure _ ->
        let base = string_of_term tm in
        let rec fresh k =
          let n = if k = 0 then base else base ^ "_" ^ string_of_int k in
          if exists (fun (_,m) -> m = n) !table then fresh (k + 1) else n in
        let nm = fresh 0 in
        table := (tm,nm) :: !table; nm in
    let rec fm_of tm =
      match tm with
        Const("EMPTY",_) -> Topdec.Empty
      | Const("UNIV",_) -> Topdec.Univ
      | Comb(Comb(Const("UNION",_),a),b) -> Topdec.Union(fm_of a,fm_of b)
      | Comb(Comb(Const("INTER",_),a),b) -> Topdec.Inter(fm_of a,fm_of b)
      | Comb(Comb(Const("DIFF",_),a),b) -> Topdec.Diff(fm_of a,fm_of b)
      | _ ->
          if tm = space_tm then Topdec.Space
          else if is_comb tm && rator tm = interior_tm
          then Topdec.Interior(fm_of(rand tm))
          else if is_comb tm && rator tm = closure_tm
          then Topdec.Closure(fm_of(rand tm))
          else if is_comb tm && rator tm = frontier_tm
          then Topdec.Frontier(fm_of(rand tm))
          else Topdec.Var(name_in setvars tm) in
    let rec tm_of_fm f =
      match f with
        Topdec.Var v -> rev_assoc v !setvars
      | Topdec.Empty -> empty_tm
      | Topdec.Univ -> univ_tm
      | Topdec.Space -> space_tm
      | Topdec.Union(a,b) -> mk_bin union_tm (tm_of_fm a) (tm_of_fm b)
      | Topdec.Inter(a,b) -> mk_bin inter_tm (tm_of_fm a) (tm_of_fm b)
      | Topdec.Diff(a,b) -> mk_bin diff_tm (tm_of_fm a) (tm_of_fm b)
      | Topdec.Interior a -> mk_comb(interior_tm,tm_of_fm a)
      | Topdec.Closure a -> mk_comb(closure_tm,tm_of_fm a)
      | Topdec.Frontier a -> mk_comb(frontier_tm,tm_of_fm a) in
    (* From HOL statements to Topdec statements, with |- tm <=> canonical.  *)
    (* If conn is set, connected_in becomes Topdec.Conn; otherwise it is    *)
    (* left uninterpreted like any other unknown atom.                      *)
    let and_tm = `(/\)` and or_tm = `(\/)` and imp_tm = `(==>)`
    and not_tm = `(~)` and iff_tm = `(<=>)` in
    let rec stmt_of conn tm =
      match tm with
        Const("T",_) -> Topdec.Tt,REFL tm
      | Const("F",_) -> Topdec.Ff,REFL tm
      | Comb(Const("~",_),p) ->
          let s,th = stmt_of conn p in Topdec.Not s,AP_TERM not_tm th
      | Comb(Comb(Const("/\\",_),p),q) ->
          let s1,th1 = stmt_of conn p and s2,th2 = stmt_of conn q in
          Topdec.And(s1,s2),MK_BINOP and_tm (th1,th2)
      | Comb(Comb(Const("\\/",_),p),q) ->
          let s1,th1 = stmt_of conn p and s2,th2 = stmt_of conn q in
          Topdec.Or(s1,s2),MK_BINOP or_tm (th1,th2)
      | Comb(Comb(Const("==>",_),p),q) ->
          let s1,th1 = stmt_of conn p and s2,th2 = stmt_of conn q in
          Topdec.Imp(s1,s2),MK_BINOP imp_tm (th1,th2)
      | Comb(Comb(Const("=",_),p),q) when type_of p = bool_ty ->
          let s1,th1 = stmt_of conn p and s2,th2 = stmt_of conn q in
          Topdec.Iff(s1,s2),MK_BINOP iff_tm (th1,th2)
      | Comb(Comb(Const("=",_),a),b) when type_of a = setty ->
          if b = empty_tm then
            Topdec.Emp(fm_of a),ISPEC a TOPDEC_EMPTY_EMP
          else if a = empty_tm then
            Topdec.Emp(fm_of b),ISPEC b TOPDEC_EMPTY_EMP_ALT
          else
            let fa = fm_of a and fb = fm_of b in
            Topdec.Emp(Topdec.Union(Topdec.Diff(fa,fb),Topdec.Diff(fb,fa))),
            ISPECL [a;b] TOPDEC_EQ_EMP
      | Comb(Comb(Const("SUBSET",_),a),b) when type_of a = setty ->
          let fa = fm_of a and fb = fm_of b in
          Topdec.Emp(Topdec.Diff(fa,fb)),ISPECL [a;b] TOPDEC_SUBSET_EMP
      | Comb(Comb(Const("DISJOINT",_),a),b) when type_of a = setty ->
          let fa = fm_of a and fb = fm_of b in
          Topdec.Emp(Topdec.Inter(fa,fb)),ISPECL [a;b] TOPDEC_DISJOINT_EMP
      | Comb(Comb(Const("open_in",_),t),a) when t = top ->
          let fa = fm_of a in
          Topdec.Emp(Topdec.Diff(fa,Topdec.Interior fa)),
          ISPECL [top;a] TOPDEC_OPEN_EMP
      | Comb(Comb(Const("closed_in",_),t),a) when t = top ->
          let fa = fm_of a in
          Topdec.Emp(Topdec.Union(Topdec.Diff(fa,Topdec.Space),
                                  Topdec.Diff(Topdec.Closure fa,fa))),
          ISPECL [top;a] TOPDEC_CLOSED_EMP
      | Comb(Comb(Const("IN",_),x),a) when type_of a = setty ->
          Topdec.Mem(name_in points x,fm_of a),REFL tm
      | Comb(Comb(Const("connected_in",_),t),a) when conn && t = top ->
          Topdec.Conn(fm_of a),REFL tm
      | _ -> Topdec.Prop(name_in props tm),REFL tm in
    let xvar = mk_var("x",ety) in
    let canon_emp f =
      let t = tm_of_fm f in
      let v = variant (frees t) xvar in
      mk_forall(v,mk_neg(mk_in v t)) in
    let rec tm_of_stmt st =
      match st with
        Topdec.Tt -> `T`
      | Topdec.Ff -> `F`
      | Topdec.Emp f -> canon_emp f
      | Topdec.Mem(x,f) -> mk_in (rev_assoc x !points) (tm_of_fm f)
      | Topdec.Conn f -> failwith "tm_of_stmt: connectedness"
      | Topdec.Cprop f -> failwith "tm_of_stmt: connectedness"
      | Topdec.Prop p -> rev_assoc p !props
      | Topdec.Not a -> mk_neg(tm_of_stmt a)
      | Topdec.And(a,b) -> mk_conj(tm_of_stmt a,tm_of_stmt b)
      | Topdec.Or(a,b) -> mk_disj(tm_of_stmt a,tm_of_stmt b)
      | Topdec.Imp(a,b) -> mk_imp(tm_of_stmt a,tm_of_stmt b)
      | Topdec.Iff(a,b) -> mk_iff(tm_of_stmt a,tm_of_stmt b) in
    (* The parts of the statement that were not understood: every term      *)
    (* treated as a variable that is not one, the topology if it is not a   *)
    (* variable, and every variable that is both a point and a proposition  *)
    (* (the points then have type bool), since nothing here connects the    *)
    (* two.  Each is listed once.                                           *)
    let foreign () =
      let pts = map fst !points and prs = map fst !props in
      let odd tm = not (is_var tm) || (mem tm pts && mem tm prs) in
      rev (rev_itlist insert
            (filter odd (top :: rev prs @ rev (map fst !setvars) @ rev pts))
            []) in
    (* Printing of a counter-model, in the terms of the statement. *)
    let conn_tm =
      mk_mconst("connected_in",
                mk_fun_ty (type_of top) (mk_fun_ty setty bool_ty)) in
    let show m =
      Topdec.print_model_with (string_of_term space_tm)
        (fun f ->
           try string_of_term (mk_comb(mk_comb(conn_tm,top),tm_of_fm f))
           with Failure _ -> "connected " ^ Topdec.string_of_fm f)
        m in
    top,ety,setty,
    (space_tm,empty_tm,univ_tm,inter_tm,diff_tm,interior_tm),
    mk_in,mk_bin,setvars,points,fm_of,tm_of_fm,stmt_of,canon_emp,tm_of_stmt,
    foreign,show;;

(* What to do with a counter-model.  It settles the matter only if the       *)
(* whole statement was understood.  Otherwise it is a counter-model for the  *)
(* reading in which the other parts are variables, and the statement may     *)
(* well be true.                                                             *)

let topdec_refuted foreign show m =
  match foreign() with
    [] ->
      if !topdec_show_countermodel then
        (print_string
           ("TOPDEC_RULE: not valid in all topological spaces; " ^
            "counter-model:\n");
         show m)
      else ();
      failwith "TOPDEC_RULE: not valid in all topological spaces"
  | tms ->
      if !topdec_show_countermodel then
        (print_string
           ("TOPDEC_RULE: no proof found.  These terms are outside the " ^
            "language\nunderstood and were treated as variables:\n");
         do_list
           (fun tm ->
              print_string
               ("  `" ^ string_of_term tm ^ "`" ^
                (if is_var tm
                 then " (as a point and as a proposition, unrelated)"
                 else "") ^ "\n"))
           tms;
         print_string "Read that way, the statement fails in this model:\n";
         show m)
      else ();
      failwith "TOPDEC_RULE: not proved; some terms are not understood";;

let TOPDEC_BASIC_RULE =
  let expand_eqs =
    [IN_UNION; IN_INTER; IN_DIFF; TOPDEC_IN_FRONTIER;
     TOPDEC_NOT_IN_UNION; TOPDEC_NOT_IN_INTER; TOPDEC_NOT_IN_DIFF;
     TOPDEC_NOT_IN_FRONTIER] in
  let rec assume_conj tm =
    if is_conj tm then
      let l,r = dest_conj tm in CONJ (assume_conj l) (assume_conj r)
    else ASSUME tm in
  let false_tm = `F` and nottrue_tm = `~T` in
  fun body ->
    let top,ety,setty,
        (space_tm,empty_tm,univ_tm,inter_tm,diff_tm,interior_tm),
        mk_in,mk_bin,setvars,points,fm_of,tm_of_fm,stmt_of,canon_emp,
        tm_of_stmt,foreign,show = topdec_context body in
    let tm_of_sfm x (sg,f) =
      let t = mk_in x (tm_of_fm f) in if sg then t else mk_neg t in
    (* A variable for a point that the statement does not name.  One is     *)
    (* enough, since it is generalized before it is used again.             *)
    let pv = hd(genvars [body] [ety]) in
    (* Replaying a derivation about the point x.  The result is a theorem    *)
    (* with conclusion F whose hypotheses are facts about x, together with   *)
    (* the hypotheses of the theorems gths, which say that certain sets      *)
    (* are empty.                                                            *)
    let rec refute memo gths x prf =
      match prf with
        Topdec.Close f ->
          let p = mk_in x (tm_of_fm f) in
          MP (NOT_ELIM (ASSUME (mk_neg p))) (ASSUME p)
      | Topdec.Trivempty ->
          MP (NOT_ELIM (ISPEC x NOT_IN_EMPTY)) (ASSUME (mk_in x empty_tm))
      | Topdec.Trivuniv ->
          MP (NOT_ELIM (ASSUME (mk_neg (mk_in x univ_tm)))) (ISPEC x IN_UNIV)
      | Topdec.Alpha(sf,p) ->
          let th = refute memo gths x p in
          let hth = ASSUME (tm_of_sfm x sf) in
          let cths =
            (match sf with
               (true,Topdec.Interior _) ->
                 CONJUNCTS (MATCH_MP TOPDEC_IN_INTERIOR_IMP hth)
             | (true,Topdec.Closure _) ->
                 [MATCH_MP TOPDEC_IN_CLOSURE_IMP hth]
             | (false,Topdec.Closure a) ->
                 [MP (MP (ISPECL [top; tm_of_fm a; x]
                            TOPDEC_NOT_IN_CLOSURE_IMP)
                         (ASSUME (mk_in x space_tm))) hth]
             | _ -> CONJUNCTS (GEN_REWRITE_RULE I expand_eqs hth)) in
          itlist PROVE_HYP cths th
      | Topdec.Beta(sf,p1,p2) ->
          let th1 = refute memo gths x p1
          and th2 = refute memo gths x p2 in
          let dth = GEN_REWRITE_RULE I expand_eqs (ASSUME (tm_of_sfm x sf)) in
          DISJ_CASES dth th1 th2
      | Topdec.Splitspace(p1,p2) ->
          let th1 = refute memo gths x p1
          and th2 = refute memo gths x p2 in
          DISJ_CASES (SPEC (mk_in x space_tm) EXCLUDED_MIDDLE) th1 th2
      | Topdec.Jump(dem,boxes,dias,p) ->
          (* The set whose interior contains exactly the nearby points. *)
          let pieces =
            (0,space_tm) ::
            (map (fun b -> (1,tm_of_fm b)) boxes @
             map (fun d -> (2,mk_bin diff_tm space_tm (tm_of_fm d))) dias) in
          let bset = end_itlist (mk_bin inter_tm) (map snd pieces) in
          let piece_conv (k,_) =
            if k = 0 then GEN_REWRITE_CONV I [TOPDEC_INT_SPACE]
            else if k = 1 then ALL_CONV
            else GEN_REWRITE_CONV I [TOPDEC_INT_COMPL] in
          let rec box_conv ps tm =
            match ps with
              [pc] -> piece_conv pc tm
            | pc :: rest ->
                (GEN_REWRITE_CONV I [TOPDEC_INT_INTER] THENC
                 COMB2_CONV (RAND_CONV (piece_conv pc)) (box_conv rest)) tm
            | [] -> failwith "box_conv" in
          let intb = mk_comb(interior_tm,bset) in
          (* The lemma for this jump does not depend on the point x, so it  *)
          (* is proved once and then reused.                                *)
          let jth =
            try assoc (dem,boxes,dias) !memo with Failure _ ->
              let y = pv in
              let ye = mk_in y intb in
              let yeq = box_conv pieces ye in
              let sub = refute_node memo gths y p in
              let sub1 =
                itlist PROVE_HYP (CONJUNCTS (EQ_MP yeq (ASSUME ye))) sub in
              let th =
                (match dem with
                   (false,Topdec.Interior a) ->
                     MATCH_MP TOPDEC_JUMP_INT
                      (GEN y (DISCH ye (CCONTR (mk_in y (tm_of_fm a)) sub1)))
                 | (true,Topdec.Closure a) ->
                     MATCH_MP TOPDEC_JUMP_CL
                      (GEN y (DISCH ye
                        (NOT_INTRO (DISCH (mk_in y (tm_of_fm a)) sub1))))
                 | _ -> failwith "refute: unexpected demand") in
              memo := ((dem,boxes,dias),th) :: !memo; th in
          let xeq = box_conv pieces (mk_in x intb) in
          let xth = EQ_MP (SYM xeq) (assume_conj (rand (concl xeq))) in
          let th4 = MP (SPEC x jth) xth in
          if fst dem then MP (NOT_ELIM th4) (ASSUME (dest_neg (concl th4)))
          else MP (NOT_ELIM (ASSUME (mk_neg (concl th4)))) th4
    and refute_node memo gths x prf =
      itlist (fun g th -> PROVE_HYP (SPEC x g) th) gths
             (refute memo gths x prf) in
    (* A leaf: a theorem with conclusion F whose hypotheses are the atomic  *)
    (* statements that the leaf shows to be jointly impossible.             *)
    let leaf_thms = ref [] in
    let leaf_thm (lf:Topdec.leaf) =
      try snd(find (fun (l,_) -> l == lf) !leaf_thms) with Failure _ ->
        let gths = map (fun t -> ASSUME (canon_emp t)) lf.Topdec.lglobals in
        let memo = ref [] in
        let th =
          (match lf.Topdec.lkind with
             Topdec.Witness s ->
               let th = refute_node memo gths pv lf.Topdec.lproof in
               let eth =
                 GEN pv (NOT_INTRO (DISCH (mk_in pv (tm_of_fm s)) th)) in
               MP (NOT_ELIM (ASSUME (mk_neg (concl eth)))) eth
           | Topdec.Named nm ->
               refute_node memo gths (rev_assoc nm !points) lf.Topdec.lproof
           | Topdec.Anypoint ->
               refute_node memo gths pv lf.Topdec.lproof) in
        leaf_thms := (lf,th) :: !leaf_thms; th in
    (* Replaying the top-level derivation. *)
    let tm_of_signed (sg,st) =
      let t = tm_of_stmt st in if sg then t else mk_neg t in
    let expanded sf =
      let hth = ASSUME (tm_of_signed sf) in
      match sf with
        (true,Topdec.And(_,_)) -> hth
      | (true,Topdec.Or(_,_)) -> hth
      | (true,Topdec.Not _) -> hth
      | _ -> GEN_REWRITE_RULE I TOPDEC_PROP_EQS hth in
    let rec trefute tp =
      match tp with
        Topdec.Tclose st ->
          let p = tm_of_stmt st in
          MP (NOT_ELIM (ASSUME (mk_neg p))) (ASSUME p)
      | Topdec.Ttriv(sg,_) ->
          if sg then ASSUME false_tm
          else MP (NOT_ELIM (ASSUME nottrue_tm)) TRUTH
      | Topdec.Talpha(sf,p) ->
          let th = trefute p in
          let eth = expanded sf in
          let cths =
            (match sf with
               (_,Topdec.Not _) -> [eth]
             | _ -> [CONJUNCT1 eth; CONJUNCT2 eth]) in
          itlist PROVE_HYP cths th
      | Topdec.Tbeta(sf,p1,p2) ->
          let th1 = trefute p1 and th2 = trefute p2 in
          let dth = expanded sf in
          let d1,d2 = dest_disj (concl dth) in
          let feed d th =
            match sf with
              (_,Topdec.Iff(_,_)) ->
                let ath = ASSUME d in
                PROVE_HYP (CONJUNCT1 ath) (PROVE_HYP (CONJUNCT2 ath) th)
            | _ -> th in
          DISJ_CASES dth (feed d1 th1) (feed d2 th2)
      | Topdec.Tleaf lf -> leaf_thm lf in
    let st,eqth = stmt_of false body in
    let t0 = Sys.time() in
    let outcome = Topdec.decide st in
    let t1 = Sys.time() in
    match outcome with
      Topdec.Invalid m -> topdec_refuted foreign show m
    | Topdec.Valid tp ->
        if !topdec_verbose then
          (let lvs = Topdec.tleaves tp in
           print_string
            ("TOPDEC_RULE: " ^ string_of_int (Topdec.tproof_size tp) ^
             " top-level steps, " ^ string_of_int (length lvs) ^
             " leaves, " ^
             string_of_int
               (itlist (fun lf n -> n + Topdec.proof_size lf.Topdec.lproof)
                       lvs 0) ^ " steps about points\n")) else ();
        let th = EQ_MP (SYM eqth) (CCONTR (tm_of_stmt st) (trefute tp)) in
        let t2 = Sys.time() in
        topdec_times := (t1 -. t0,t2 -. t1);
        if hyp th = [] && aconv (concl th) body then th
        else failwith "TOPDEC_RULE: internal error (replay)";;

(* ------------------------------------------------------------------------- *)
(* Connectedness: a set is connected iff it lies in the space and no set b   *)
(* splits it into two nonempty parts whose closures do not meet inside it.   *)
(* The proof uses the basic procedure for both directions.                   *)
(* ------------------------------------------------------------------------- *)

let TOPDEC_CONN_EQ = prove
 (`!top s:A->bool.
        connected_in top s <=>
        !b. s SUBSET topspace top /\
            (s INTER b = {} \/ s DIFF b = {} \/
             ~(s INTER top closure_of (s INTER b) INTER
               top closure_of (s DIFF b) = {}))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONNECTED_IN_SEPARATION] THEN EQ_TAC THENL
   [STRIP_TAC THEN X_GEN_TAC `b:A->bool` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s INTER b:A->bool`; `s DIFF b:A->bool`] o
      REWRITE_RULE[NOT_EXISTS_THM]) THEN
    POP_ASSUM MP_TAC THEN
    W(fun (asl,w) -> ACCEPT_TAC(TOPDEC_BASIC_RULE w));
    DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `{}:A->bool`) THEN SIMP_TAC[];
      REWRITE_TAC[NOT_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`c1:A->bool`; `c2:A->bool`] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `c1:A->bool`) THEN
      W(fun (asl,w) -> ACCEPT_TAC(TOPDEC_BASIC_RULE w))]]);;

let TOPDEC_CONN_ELIM = prove
 (`!top s b:A->bool.
        connected_in top s
        ==> s SUBSET topspace top /\
            (s INTER b = {} \/ s DIFF b = {} \/
             ~(s INTER top closure_of (s INTER b) INTER
               top closure_of (s DIFF b) = {}))`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [TOPDEC_CONN_EQ] THEN
  DISCH_THEN(ACCEPT_TAC o SPEC `b:A->bool`));;

let TOPDEC_CONN_INTRO_EX = prove
 (`!top s:A->bool.
        ?b. s SUBSET topspace top /\
            (s INTER b = {} \/ s DIFF b = {} \/
             ~(s INTER top closure_of (s INTER b) INTER
               top closure_of (s DIFF b) = {}))
            ==> connected_in top s`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (BINDER_CONV o RAND_CONV) [TOPDEC_CONN_EQ] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Subtopologies.  Every notion handled can be expressed in the original     *)
(* topology, so subtopologies are simply rewritten away.  The library has    *)
(* suitable theorems for closure (CLOSURE_OF_SUBTOPOLOGY), closed sets       *)
(* (CLOSED_IN_INTER_CLOSURE_OF) and connectedness                            *)
(* (CONNECTED_IN_SUBTOPOLOGY); here are the ones for open sets, interior     *)
(* and frontier.                                                             *)
(* ------------------------------------------------------------------------- *)

let TOPDEC_OPEN_IN_SUBTOPOLOGY = prove
 (`!top u s:A->bool.
        open_in (subtopology top u) s <=>
        s SUBSET u /\
        s SUBSET top interior_of (s UNION (topspace top DIFF u))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`top:A topology`; `s UNION (topspace top DIFF u):A->bool`;
                   `t:A->bool`] INTERIOR_OF_MAXIMAL) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    STRIP_TAC THEN
    EXISTS_TAC `top interior_of (s UNION (topspace top DIFF u)):A->bool` THEN
    REWRITE_TAC[OPEN_IN_INTERIOR_OF] THEN
    MP_TAC(ISPECL [`top:A topology`; `s UNION (topspace top DIFF u):A->bool`]
        INTERIOR_OF_SUBSET) THEN
    ASM SET_TAC[]]);;

let TOPDEC_INTERIOR_OF_SUBTOPOLOGY = prove
 (`!top u s:A->bool.
        (subtopology top u) interior_of s =
        u INTER top interior_of (s UNION (topspace top DIFF u))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[interior_of; OPEN_IN_SUBTOPOLOGY] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC)) THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `t:A->bool` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN ASM SET_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `t INTER u:A->bool` THEN
    CONJ_TAC THENL
     [EXISTS_TAC `t:A->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM SET_TAC[]]);;

let TOPDEC_FRONTIER_OF_SUBTOPOLOGY = prove
 (`!top u s:A->bool.
        (subtopology top u) frontier_of s =
        (subtopology top u) closure_of s DIFF
        (subtopology top u) interior_of s`,
  REWRITE_TAC[frontier_of]);;

(* The rewrites applied to a goal before anything else.  The last ones turn  *)
(* statements about all points, or some point, of a set into statements      *)
(* about the set.                                                            *)

let TOPDEC_ALL_NOT_IN = prove
 (`!s:A->bool. (!x. ~(x IN s)) <=> s = {}`,
  SET_TAC[]);;

let TOPDEC_UNFOLD_CONV =
  PURE_REWRITE_CONV
   [GSYM CONNECTED_IN_TOPSPACE; separated_in; PSUBSET;
    SUBTOPOLOGY_SUBTOPOLOGY; SUBTOPOLOGY_TOPSPACE; SUBTOPOLOGY_UNIV;
    TOPSPACE_SUBTOPOLOGY; CLOSURE_OF_SUBTOPOLOGY;
    TOPDEC_INTERIOR_OF_SUBTOPOLOGY; TOPDEC_FRONTIER_OF_SUBTOPOLOGY;
    TOPDEC_OPEN_IN_SUBTOPOLOGY; CLOSED_IN_INTER_CLOSURE_OF;
    CONNECTED_IN_SUBTOPOLOGY;
    GSYM SUBSET; GSYM EXTENSION; EQ_UNIV; TOPDEC_ALL_NOT_IN;
    MEMBER_NOT_EMPTY];;

(* Quantifiers inside a statement are moved to the front where that gives    *)
(* an equivalent universal statement: universal ones out of positive         *)
(* positions (conclusions), existential ones out of negative positions       *)
(* (hypotheses).  The others stay where they are, and such a quantified      *)
(* subformula is then treated as an uninterpreted proposition; in            *)
(* particular a universally quantified hypothesis is left alone, so that     *)
(* it does not swallow the hypotheses next to it.                            *)

let TOPDEC_PULL_CONV =
  let pos_conv =
    GEN_REWRITE_CONV I
     [LEFT_AND_FORALL_THM; RIGHT_AND_FORALL_THM; LEFT_OR_FORALL_THM;
      RIGHT_OR_FORALL_THM; RIGHT_IMP_FORALL_THM; LEFT_IMP_EXISTS_THM;
      NOT_EXISTS_THM]
  and neg_conv =
    GEN_REWRITE_CONV I
     [LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM; LEFT_OR_EXISTS_THM;
      RIGHT_OR_EXISTS_THM; RIGHT_IMP_EXISTS_THM; LEFT_IMP_FORALL_THM;
      NOT_FORALL_THM] in
  (* Move the quantifiers of the immediate subformulas to the front. *)
  let rec up pos tm =
    TRY_CONV ((if pos then pos_conv else neg_conv) THENC
              BINDER_CONV (up pos)) tm in
  let rec pull pos tm =
    let sub =
      if is_neg tm then RAND_CONV (pull (not pos))
      else if is_conj tm || is_disj tm then BINOP_CONV (pull pos)
      else if is_imp tm then
        COMB2_CONV (RAND_CONV (pull (not pos))) (pull pos)
      else if (is_forall tm && pos) || (is_exists tm && not pos)
      then BINDER_CONV (pull pos)
      else ALL_CONV in
    (sub THENC up pos) tm in
  pull true;;

(* ------------------------------------------------------------------------- *)
(* The full procedure.                                                       *)
(* ------------------------------------------------------------------------- *)

let TOPDEC_RULE =
  let is_conn tm =
    match tm with
      Comb(Const("connected_in",_),_) -> true
    | Const("connected_space",_) -> true
    | _ -> false in
  (* A statement without quantifiers, already unfolded. *)
  let core body =
    if not (can (find_term is_conn) body) then TOPDEC_BASIC_RULE body else
    let top,ety,setty,_,mk_in,mk_bin,setvars,points,fm_of,tm_of_fm,stmt_of,
        canon_emp,tm_of_stmt,foreign,show = topdec_context body in
    let st,_ = stmt_of true body in
    match Topdec.decide_conn st with
      Topdec.Cinvalid m -> topdec_refuted foreign show m
    | Topdec.Cunknown ->
        failwith "TOPDEC_RULE: gave up (limit on the search reached)"
    | Topdec.Cvalid(_,insts,intros) ->
        (* A new variable for each set to be shown connected. *)
        let ithms =
          map2 (fun (f,c) cv ->
                  setvars := (cv,c) :: !setvars;
                  cv,ISPECL [top; tm_of_fm f] TOPDEC_CONN_INTRO_EX)
               intros (genvars [body] (map (fun _ -> setty) intros)) in
        let h1s =
          map (fun (cv,ex) ->
                 let bv,bod = dest_exists (concl ex) in vsubst [cv,bv] bod)
              ithms in
        (* The instances of connectedness that are needed. *)
        let eths =
          map (fun (f,b) ->
                 ISPECL [top; tm_of_fm f; tm_of_fm b] TOPDEC_CONN_ELIM)
              insts in
        if !topdec_verbose then
          (print_string
            ("TOPDEC_RULE: " ^ string_of_int (length eths) ^
             " instances of connectedness, " ^ string_of_int (length h1s) ^
             " sets to be shown connected\n");
           do_list (fun th -> print_thm th; print_newline()) eths)
        else ();
        let goal = itlist (curry mk_imp) (map concl eths @ h1s) body in
        (* The search found that these instances suffice, so the basic     *)
        (* procedure can only fail here if something is wrong.              *)
        let shown = !topdec_show_countermodel in
        topdec_show_countermodel := false;
        let gth =
          (try TOPDEC_BASIC_RULE goal
           with e ->
             topdec_show_countermodel := shown;
             (match e with
                Failure _ ->
                  failwith "TOPDEC_RULE: internal error (connectedness)"
              | _ -> raise e)) in
        topdec_show_countermodel := shown;
        let th1 = rev_itlist (fun e th -> MP th e) eths gth in
        let th2 = funpow (length h1s) UNDISCH th1 in
        itlist (fun (cv,ex) th -> CHOOSE (cv,ex) th) ithms th2 in
  (* The same with t as the topology; reports are printed if show is set. *)
  let with_top t show body =
    let shown = !topdec_show_countermodel in
    let restore () =
      topdec_top := None; topdec_show_countermodel := shown in
    topdec_top := Some t;
    topdec_show_countermodel := shown && show;
    try let th = core body in restore (); th
    with e -> restore (); raise e in
  let rec rule tm =
    let vs,body0 = strip_forall tm in
    (* A conjunction of quantified statements is proved piece by piece. *)
    if is_conj body0 && exists is_forall (conjuncts body0) then
      let l,r = dest_conj body0 in GENL vs (CONJ (rule l) (rule r))
    else
    (* Unfold the notions that are definable in the language handled, and *)
    (* move universal quantifiers out of positions where that is sound.   *)
    let nth = (TOPDEC_UNFOLD_CONV THENC TOPDEC_PULL_CONV) body0 in
    let body = rand (concl nth) in
    if is_forall body then GENL vs (EQ_MP (SYM nth) (rule body)) else
    let th =
      (match topdec_tops body with
         t :: (_ :: _ as rest) ->
           let rec attempt t rest =
             match rest with
               [] -> with_top t true body
             | u :: more ->
                 (try with_top t false body
                  with Failure _ -> attempt u more) in
           attempt t rest
       | _ -> core body) in
    GENL vs (EQ_MP (SYM nth) th) in
  rule;;

let (TOPDEC_TAC:tactic) = fun (asl,w) -> ACCEPT_TAC (TOPDEC_RULE w) (asl,w);;

(* The same, using the assumptions of the goal as well: they are all added   *)
(* to it as hypotheses.  Assumptions outside the language do no harm; they   *)
(* count as uninterpreted propositions.                                      *)

let (ASM_TOPDEC_TAC:tactic) = REPEAT(POP_ASSUM MP_TAC) THEN TOPDEC_TAC;;

(* ------------------------------------------------------------------------- *)
(* A little search beyond the language of the rule.                          *)
(*                                                                           *)
(* TOPDEC_SEARCH_TAC unfolds membership of set comprehensions, strips the    *)
(* goal, splitting equivalences into their two directions, and then tries    *)
(* ASM_TOPDEC_TAC on each subgoal: as it is; for a goal ?v. p or ?v w. p,    *)
(* with candidate witnesses; and all that again after adding one instance    *)
(* of a universally quantified assumption (of its first variable).  The      *)
(* candidates are the terms of the right type in the goal and assumptions,   *)
(* before and after unfolding, and for sets also their interiors, closures   *)
(* and complements in the space, smallest first.  Each attempt is one run    *)
(* of the decision procedure, so this is a heuristic, but a cheap one.  If   *)
(* topdec_verbose is set, the witnesses and instances that worked are        *)
(* printed, and a proof can then use EXISTS_TAC and ISPEC instead.           *)
(* ------------------------------------------------------------------------- *)

let topdec_candidates (asl,w) =
  let raw = w :: map (concl o snd) asl in
  let unfolded = map (fun tm -> rand(concl(TOPDEC_UNFOLD_CONV tm))) raw in
  let tms = raw @ unfolded in
  let fvs = freesl tms in
  let tops = topdec_tops (list_mk_conj unfolded) in
  let subterms =
    setify
     (itlist
       (fun tm acc ->
          find_terms (fun u -> not (is_abs u) && subset (frees u) fvs) tm @
          acc)
       tms []) in
  let size tm = length (find_terms (fun _ -> true) tm) in
  let apply2 op x y = mk_icomb(mk_icomb(op,x),y) in
  fun ty ->
    let base = filter (fun u -> type_of u = ty) subterms in
    let derived =
      itlist
       (fun top acc ->
          let ety = hd(snd(dest_type(type_of top))) in
          if ty <> mk_fun_ty ety bool_ty then acc else
          let space = mk_icomb(`topspace:A topology->A->bool`,top) in
          map (apply2 `(interior_of):A topology->(A->bool)->A->bool` top)
              base @
          map (apply2 `(closure_of):A topology->(A->bool)->A->bool` top)
              base @
          map (apply2 `(DIFF):(A->bool)->(A->bool)->A->bool` space) base @
          acc)
       tops [] in
    sort (fun a b -> size a < size b) (setify (base @ derived));;

let (TOPDEC_SEARCH_TAC:tactic) =
  let take n l = if length l <= n then l else fst(chop_list n l) in
  let quote tm = "`" ^ string_of_term tm ^ "`" in
  (* An attempt: nothing is printed if it fails, and what it was if it     *)
  (* works and topdec_verbose is set.                                      *)
  let attempt what (tac:tactic) : tactic = fun g ->
    let shown = !topdec_show_countermodel in
    topdec_show_countermodel := false;
    let r =
      (try tac g with e -> topdec_show_countermodel := shown; raise e) in
    topdec_show_countermodel := shown;
    (if !topdec_verbose && what <> "" then
       print_string ("TOPDEC_SEARCH_TAC: " ^ what ^ "\n")
     else ());
    r in
  let witness_tac : tactic = fun (asl,w as g) ->
    if not (is_exists w) then attempt "" ASM_TOPDEC_TAC g else
    let vs,_ = strip_exists w in
    let cands = topdec_candidates g in
    let tacs =
      (match vs with
         [v] ->
           map (fun c -> attempt ("witness " ^ quote c)
                           (EXISTS_TAC c THEN ASM_TOPDEC_TAC))
               (take 40 (cands (type_of v)))
       | [v1;v2] ->
           allpairs
            (fun c1 c2 ->
               attempt ("witnesses " ^ quote c1 ^ ", " ^ quote c2)
                 (EXISTS_TAC c1 THEN EXISTS_TAC c2 THEN ASM_TOPDEC_TAC))
            (take 12 (cands (type_of v1))) (take 12 (cands (type_of v2)))
       | _ -> []) in
    try FIRST tacs g with Failure _ ->
      failwith ("no witness found (" ^ string_of_int (length tacs) ^
                " tried)") in
  let search_tac : tactic = fun (asl,w as g) ->
    try witness_tac g with Failure m0 ->
    let cands = topdec_candidates g in
    let tacs =
      flat
       (map (fun (_,th) ->
               if not (is_forall (concl th)) then [] else
               let v = fst(dest_forall (concl th)) in
               map (fun c ->
                      attempt ("instance " ^ quote c ^ " of " ^
                               quote (concl th))
                        (ASSUME_TAC (ISPEC c th) THEN witness_tac))
                   (take 16 (cands (type_of v))))
            asl) in
    try FIRST tacs g with Failure _ ->
      failwith ("TOPDEC_SEARCH_TAC: " ^ quote w ^ ": " ^ m0 ^
                (if tacs = [] then ""
                 else "; no instance of an assumption helped")) in
  PURE_REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
  REPEAT (STRIP_TAC ORELSE EQ_TAC) THEN search_tac;;

(* ------------------------------------------------------------------------- *)
(* Examples.                                                                 *)
(* ------------------------------------------------------------------------- *)

(****

TOPDEC_RULE
 `!top s:A->bool.
        top closure_of (top interior_of (top closure_of (top interior_of s))) =
        top closure_of (top interior_of s)`;;

TOPDEC_RULE
 `!top s t:A->bool.
        open_in top s
        ==> top closure_of (s INTER top closure_of t) =
            top closure_of (s INTER t)`;;

TOPDEC_RULE
 `!top u s:A->bool.
        open_in (subtopology top u) s <=>
        s = u INTER top interior_of (s UNION (topspace top DIFF u))`;;

TOPDEC_RULE
 `!top s t x:A.
        connected_in top s /\ connected_in top t /\ x IN s /\ x IN t
        ==> connected_in top (s UNION t)`;;

TOPDEC_RULE
 `!top s:A->bool.
        connected_space top /\ connected_in top (top frontier_of s)
        ==> connected_in top (top closure_of s)`;;

(* This one is not valid; the rule prints a counter-model with four points. *)

TOPDEC_RULE
 `!top s:A->bool.
        connected_in top s ==> connected_in top (top interior_of s)`;;

(* As a tactic, with the hypotheses among the assumptions of the goal. *)

g `!top s t x:A.
        open_in top s /\ (!y. y IN t ==> y IN s) /\ x IN t
        ==> x IN top interior_of s`;;
e(REPEAT STRIP_TAC THEN ASM_TOPDEC_TAC);;

(* The search finds the witness top closure_of s. *)

prove
 (`!top u s. closed_in (subtopology top u) s <=>
             ?t:A->bool. closed_in top t /\ s = t INTER u`,
  TOPDEC_SEARCH_TAC);;

****)
