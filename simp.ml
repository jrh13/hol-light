(* ========================================================================= *)
(* Simplification and rewriting.                                             *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(* ========================================================================= *)

needs "itab.ml";;

(* ------------------------------------------------------------------------- *)
(* Generalized conversion (conversion plus a priority).                      *)
(* ------------------------------------------------------------------------- *)

type gconv = int * conv;;

(* ------------------------------------------------------------------------- *)
(* Primitive rewriting conversions: unconditional and conditional equations. *)
(* ------------------------------------------------------------------------- *)

let REWR_CONV = PART_MATCH lhs;;

let IMP_REWR_CONV = PART_MATCH (lhs o snd o dest_imp);;

(* ------------------------------------------------------------------------- *)
(* Versions with ordered rewriting. We must have l' > r' for the rewrite     *)
(* |- l = r (or |- c ==> (l = r)) to apply.                                  *)
(* ------------------------------------------------------------------------- *)

let ORDERED_REWR_CONV ord th =
  let basic_conv = REWR_CONV th in
  fun tm ->
    let thm = basic_conv tm in
    let l,r = dest_eq(concl thm) in
    if ord l r then thm
    else failwith "ORDERED_REWR_CONV: wrong orientation";;

let ORDERED_IMP_REWR_CONV ord th =
  let basic_conv = IMP_REWR_CONV th in
  fun tm ->
    let thm = basic_conv tm in
    let l,r = dest_eq(rand(concl thm)) in
    if ord l r then thm
    else failwith "ORDERED_IMP_REWR_CONV: wrong orientation";;

(* ------------------------------------------------------------------------- *)
(* Standard AC-compatible term ordering: a "dynamic" lexicographic ordering. *)
(*                                                                           *)
(* This is a slight hack to make AC normalization work. However I *think*    *)
(* it's properly AC compatible, i.e. monotonic and total, WF on ground terms *)
(* (over necessarily finite signature) and with the properties for any       *)
(* binary operator +:                                                        *)
(*                                                                           *)
(*         (x + y) + z > x + (y + z)                                         *)
(*         x + y > y + x                   iff x > y                         *)
(*         x + (y + z) > y + (x + z)       iff x > y                         *)
(*                                                                           *)
(* The idea is that when invoking lex ordering with identical head operator  *)
(* "f", one sticks "f" at the head of an otherwise arbitrary ordering on     *)
(* subterms (the built-in CAML one). This avoids the potentially inefficient *)
(* calculation of term size in the standard orderings.                       *)
(* ------------------------------------------------------------------------- *)

let term_order =
  let rec lexify ord l1 l2 =
    if l1 = [] then false
    else if l2 = [] then true else
    let h1 = hd l1 and h2 = hd l2 in
    ord h1 h2 || (compare h1 h2 = 0 && lexify ord (tl l1) (tl l2)) in
  let rec dyn_order top tm1 tm2 =
    let f1,args1 = strip_comb tm1
    and f2,args2 = strip_comb tm2 in
    if compare f1 f2 = 0 then
      lexify (dyn_order f1) args1 args2
    else
      if f2 = top then false
      else if f1 = top then true
      else f1 > f2 in
  dyn_order `T`;;

(* ------------------------------------------------------------------------- *)
(* Create a gconv net for a theorem as a (cond) rewrite. The "rep" flag      *)
(* will cause any trivially looping rewrites to be modified, and any that    *)
(* are permutative to be ordered w.r.t. the standard order. The idea is that *)
(* this flag will be set iff the conversion is going to get repeated.        *)
(* This includes a completely ad hoc but useful special case for ETA_AX,     *)
(* which forces a first order match (otherwise it would loop on a lambda).   *)
(* ------------------------------------------------------------------------- *)

let net_of_thm rep th =
  let tm = concl th in
  let lconsts = freesl (hyp th) in
  let matchable = can o term_match lconsts in
  match tm with
    Comb(Comb(Const("=",_),(Abs(x,Comb(Var(s,ty) as v,x')) as l)),v')
         when x' = x && v' = v && not(x = v) ->
        let conv tm =
          match tm with
            Abs(y,Comb(t,y')) when y = y' && not(free_in y t) ->
              INSTANTIATE(term_match [] v t) th
          | _ -> failwith "REWR_CONV (ETA_AX special case)" in
        enter lconsts (l,(1,conv))
  | Comb(Comb(Const("=",_),l),r) ->
      if rep && free_in l r then
        let th' = EQT_INTRO th in
        enter lconsts (l,(1,REWR_CONV th'))
      else if rep && matchable l r && matchable r l then
        enter lconsts (l,(1,ORDERED_REWR_CONV term_order th))
      else enter lconsts (l,(1,REWR_CONV th))
  | Comb(Comb(_,t),Comb(Comb(Const("=",_),l),r)) ->
        if rep && free_in l r then
          let th' = DISCH t (EQT_INTRO(UNDISCH th)) in
          enter lconsts (l,(3,IMP_REWR_CONV th'))
        else if rep && matchable l r && matchable r l then
          enter lconsts (l,(3,ORDERED_IMP_REWR_CONV term_order th))
        else enter lconsts(l,(3,IMP_REWR_CONV th));;

(* ------------------------------------------------------------------------- *)
(* Create a gconv net for a conversion with a term index.                    *)
(* ------------------------------------------------------------------------- *)

let net_of_conv tm conv sofar =
  enter [] (tm,(2,conv)) sofar;;

(* ------------------------------------------------------------------------- *)
(* Create a gconv net for a congruence rule (in canonical form!)             *)
(* ------------------------------------------------------------------------- *)

let net_of_cong th sofar =
  let conc,n = repeat (fun (tm,m) -> snd(dest_imp tm),m+1) (concl th,0) in
  if n = 0 then failwith "net_of_cong: Non-implicational congruence" else
  let pat = lhs conc in
  let conv = GEN_PART_MATCH (lhand o funpow n rand) th in
  enter [] (pat,(4,conv)) sofar;;

(* ------------------------------------------------------------------------- *)
(* Rewrite maker for ordinary and conditional rewrites (via "cf" flag).      *)
(*                                                                           *)
(* We follow Don in going from ~(s = t) to (s = t) = F *and* (t = s) = F.    *)
(* Well, why not? However, we don't abandon s = t where FV(t) is not a       *)
(* subset of FV(s) in favour of (s = t) = T, as he does.                     *)
(* Note: looping rewrites are not discarded here, only when netted.          *)
(* ------------------------------------------------------------------------- *)

let mk_rewrites =
  let IMP_CONJ_CONV = REWR_CONV(ITAUT `p ==> q ==> r <=> p /\ q ==> r`)
  and IMP_EXISTS_RULE =
    let cnv = REWR_CONV(ITAUT `(!x. P x ==> Q) <=> (?x. P x) ==> Q`) in
    fun v th -> CONV_RULE cnv (GEN v th) in
  let collect_condition oldhyps th =
    let conds = subtract (hyp th) oldhyps in
    if conds = [] then th else
    let jth = itlist DISCH conds th in
    let kth = CONV_RULE (REPEATC IMP_CONJ_CONV) jth in
    let cond,eqn = dest_imp(concl kth) in
    let fvs = subtract (subtract (frees cond) (frees eqn)) (freesl oldhyps) in
    itlist IMP_EXISTS_RULE fvs kth in
  let rec split_rewrites oldhyps cf th sofar =
    let tm = concl th in
    if is_forall tm then
      split_rewrites oldhyps cf (SPEC_ALL th) sofar
    else if is_conj tm then
      split_rewrites oldhyps cf (CONJUNCT1 th)
        (split_rewrites oldhyps cf (CONJUNCT2 th) sofar)
    else if is_imp tm && cf then
      split_rewrites oldhyps cf (UNDISCH th) sofar
    else if is_eq tm then
      (if cf then collect_condition oldhyps th else th)::sofar
    else if is_neg tm then
      let ths = split_rewrites oldhyps cf (EQF_INTRO th) sofar in
      if is_eq (rand tm)
      then split_rewrites oldhyps cf (EQF_INTRO (GSYM th)) ths
      else ths
    else
      split_rewrites oldhyps cf (EQT_INTRO th) sofar in
  fun cf th sofar -> split_rewrites (hyp th) cf th sofar;;

(* ------------------------------------------------------------------------- *)
(* Rewriting (and application of other conversions) based on a convnet.      *)
(* ------------------------------------------------------------------------- *)

let REWRITES_CONV net tm =
  let pconvs = lookup tm net in
  try tryfind (fun (_,cnv) -> cnv tm) pconvs
  with Failure _ -> failwith "REWRITES_CONV";;

(* ------------------------------------------------------------------------- *)
(* Decision procedures may accumulate their state in different ways (e.g.    *)
(* term nets and predicate-indexed lists of Horn clauses). To allow mixing   *)
(* of arbitrary types for state storage, we use a trick due to RJB via DRS.  *)
(* ------------------------------------------------------------------------- *)

type prover = Prover of conv * (thm list -> prover);;

let mk_prover applicator augmentor =
  let rec mk_prover state =
    let apply = applicator state
    and augment thms = mk_prover (augmentor state thms) in
    Prover(apply,augment) in
  mk_prover;;

let augment(Prover(_,aug)) thms = aug thms;;

let apply_prover(Prover(conv,_)) tm = conv tm;;

(* ------------------------------------------------------------------------- *)
(* A prover for existential goals ?x1 ... xn. p1 /\ ... /\ pk that picks the *)
(* witnesses so that each pi is a fact from the context, in the style of     *)
(* Don Syme's SATISFY in hol98. It works constructively: the theorem it      *)
(* returns is the instance |- p1' /\ ... /\ pk' with the witnesses plugged   *)
(* in, not the existential itself, so the witnesses can be read off by       *)
(* matching. This is used to instantiate extra variables in conditions. The  *)
(* facts are only extracted from the context theorems when first needed.     *)
(* ------------------------------------------------------------------------- *)

let satisfy_prover =
  let t_tm = `T` in
  let rec facts_of th acc =
    let tm = concl th in
    if is_forall tm then facts_of (SPEC_ALL th) acc
    else if is_conj tm
    then facts_of (CONJUNCT1 th) (facts_of (CONJUNCT2 th) acc)
    else if is_imp tm || tm = t_tm then acc else th::acc in
  let rec satisfy facts vs (bcs,insts,_ as i) cjs =
    match cjs with
      [] -> i
    | c::ocjs ->
        let c' = instantiate i c in
        let lconsts = subtract (frees c') vs in
        tryfind (fun th ->
          let bcs',insts',tyin = term_match lconsts c' (concl th) in
          if exists (fun (ty,v) -> ty <> v) tyin then fail() else
          satisfy facts vs (bcs'@bcs,insts'@insts,[]) ocjs) facts in
  let rec prove facts tm =
    if is_conj tm then CONJ (prove facts (lhand tm)) (prove facts (rand tm))
    else find (fun th -> aconv (concl th) tm) facts in
  let apply lfacts tm =
    let vs,bod = strip_exists tm in
    if vs = [] then failwith "satisfy_prover" else
    let facts = Lazy.force lfacts in
    (* The vs are renamed apart from the term and the facts, so that the     *)
    (* matching cannot confuse them with variables of the facts.             *)
    let gvs = genvars (tm::map concl facts) (map type_of vs) in
    let gbod = vsubst (zip gvs vs) bod in
    let i = satisfy facts gvs ([],[],[]) (conjuncts gbod) in
    prove facts (instantiate i gbod) in
  mk_prover apply
            (fun lfacts thl -> lazy(itlist facts_of thl (Lazy.force lfacts)))
            (lazy []);;

(* ------------------------------------------------------------------------- *)
(* Find an instantiation of the variables vs in a term tm by getting one of  *)
(* the provers to prove "?vs. <the conjuncts of tm involving vs>" in that    *)
(* constructive way. Any existential quantifiers round tm are treated in the *)
(* same way, so they can be "seen through" when choosing the instantiation.  *)
(* Proving the instance of tm is left to the caller.                         *)
(* ------------------------------------------------------------------------- *)

let find_witnesses provers vs tm : instantiation =
  let evs,bod = strip_exists tm in
  let avs = vs @ evs in
  let p = list_mk_conj(filter (fun c -> exists (C vfree_in c) avs)
                              (conjuncts bod)) in
  let q = list_mk_exists(avs,p) and lconsts = subtract (frees p) avs in
  let restrict l = filter (fun (_,v) -> mem v vs) l in
  tryfind (fun pr ->
    let bcs,insts,tyin = term_match lconsts p (concl(apply_prover pr q)) in
    if exists (fun (ty,v) -> ty <> v) tyin then fail()
    else restrict bcs,restrict insts,[])
  provers;;

(* ------------------------------------------------------------------------- *)
(* Type of simpsets. We have a convnet containing rewrites (implicational    *)
(* and otherwise), other term-indexed context-free conversions like          *)
(* BETA_CONV, and congruence rules. Then there is a list of provers that     *)
(* have their own way of storing and using context, and finally a rewrite    *)
(* maker function, to allow customization.                                   *)
(*                                                                           *)
(* We also have a type of (traversal) strategy, following Konrad.            *)
(* ------------------------------------------------------------------------- *)

type simpset =
  Simpset of gconv net                          (* Rewrites & congruences *)
           * (strategy -> strategy)             (* Prover for conditions  *)
           * prover list                        (* Subprovers for prover  *)
           * (thm -> thm list -> thm list)      (* Rewrite maker          *)

and strategy = simpset -> int -> term -> thm;;

(* ------------------------------------------------------------------------- *)
(* Very simple prover: recursively simplify then try provers. For a goal     *)
(* ?x1 ... xn. p we first try to find witnesses using the provers and then   *)
(* prove the instance of p recursively. Since provers may return instances   *)
(* for existential goals, EXISTS_INSTANCE turns these into the existential.  *)
(* ------------------------------------------------------------------------- *)

let basic_prover =
  let EXISTS_INSTANCE tm th =
    if aconv (concl th) tm then th else
    let vs,bod = strip_exists tm in
    let i = term_match (subtract (frees bod) vs) bod (concl th) in
    let rec build tm ws =
      match ws with
        [] -> if aconv (concl th) tm then th else fail()
      | w::ows -> let v,b = dest_exists tm in
                  EXISTS (tm,w) (build (vsubst [w,v] b) ows) in
    build tm (map (instantiate i) vs) in
  let rec basic_prover strat (Simpset(net,prover,provers,rewmaker) as ss)
                       lev tm =
    try let vs,bod = strip_exists tm in
        if vs = [] then fail() else
        let i = find_witnesses provers vs bod in
        EXISTS_INSTANCE tm (basic_prover strat ss lev (instantiate i bod))
    with Failure _ ->
    let sth = try strat ss lev tm with Failure _ -> REFL tm in
    try EQT_ELIM sth
    with Failure _ ->
      let tm' = rand(concl sth) in
      let tth = tryfind (fun pr -> EXISTS_INSTANCE tm' (apply_prover pr tm'))
                        provers in
      EQ_MP (SYM sth) tth in
  basic_prover;;

(* ------------------------------------------------------------------------- *)
(* Functions for changing or augmenting components of simpsets.              *)
(* ------------------------------------------------------------------------- *)

let ss_of_thms thms (Simpset(net,prover,provers,rewmaker)) =
  let cthms = itlist rewmaker thms [] in
  let net' = itlist (net_of_thm true) cthms net in
  Simpset(net',prover,provers,rewmaker);;

let ss_of_conv keytm conv (Simpset(net,prover,provers,rewmaker)) =
  let net' = net_of_conv keytm conv net in
  Simpset(net',prover,provers,rewmaker);;

let ss_of_congs thms (Simpset(net,prover,provers,rewmaker)) =
  let net' = itlist net_of_cong thms net in
  Simpset(net',prover,provers,rewmaker);;

let ss_of_prover newprover (Simpset(net,_,provers,rewmaker)) =
  Simpset(net,newprover,provers,rewmaker);;

let ss_of_provers newprovers (Simpset(net,prover,provers,rewmaker)) =
  Simpset(net,prover,newprovers@provers,rewmaker);;

let ss_of_maker newmaker (Simpset(net,prover,provers,_)) =
  Simpset(net,prover,provers,newmaker);;

(* ------------------------------------------------------------------------- *)
(* Perform a context-augmentation operation on a simpset.                    *)
(* ------------------------------------------------------------------------- *)

let AUGMENT_SIMPSET cth (Simpset(net,prover,provers,rewmaker)) =
  let provers' = map (C augment [cth]) provers in
  let cthms = rewmaker cth [] in
  let net' = itlist (net_of_thm true) cthms net in
  Simpset(net',prover,provers',rewmaker);;

(* ------------------------------------------------------------------------- *)
(* Depth conversions. When a conditional rewrite is applied, any variables   *)
(* in the condition that are not fixed by matching the LHS (and are not free *)
(* in the term or the hypotheses) are first instantiated, if possible, using *)
(* find_witnesses, before the prover is called on the condition. Since that  *)
(* can fix the RHS late, such an instance is checked much as net_of_thm      *)
(* checks rewrites: the LHS must not occur in the RHS, and if the instance   *)
(* is permutative it must decrease in the term ordering.                     *)
(*                                                                           *)
(* The body of an abstraction \v. b is simplified with v as it is and, if    *)
(* the result has a hypothesis in which v is free (a fact of the context     *)
(* about a free variable named like v) so that ABS fails, again with a       *)
(* variable _vk for v, numbered apart from the variables of b and of the     *)
(* hypotheses at hand (as in ABS_CONV), and also apart from the contexts     *)
(* that congruence rules have put in force on the way down, which the frames *)
(* below record: such a context may be about the variable _vk of a binder    *)
(* further out, or about a variable of that name in the term, neither of     *)
(* which need occur in b. If the new result has a hypothesis in which _vk is *)
(* free (a fact given by the user about a variable of that name), the body   *)
(* is simplified again apart from the hypotheses at hand as well, at most    *)
(* twice more. On the last pass, a rewrite whose hypotheses preclude ABS    *)
(* is skipped, so independent rewrites in the body can still succeed.        *)
(* Under n such binders complete retries took up to 2^n passes. Now a pass,  *)
(* with v or with _vk, is abandoned as soon as a step that is sure to be     *)
(* part of its result has such a hypothesis. The passes under way            *)
(* are kept on a stack of frames, and a step is sure to reach a frame unless *)
(* a frame in between can still discard it: a congruence rule may fail after *)
(* a successful simplification, by GENL for the bound variables of an        *)
(* antecedent, or by GEN_PART_MATCH when its right-hand side is not a        *)
(* variable. (An abstraction in between that takes the renaming route also   *)
(* discards a pass, but it does so at the first step with a hypothesis in    *)
(* which the variable of that pass is free, and the steps before that one    *)
(* are made again in its next pass, so they do reach the frames around       *)
(* it.) Steps in side-condition proofs and witness searches do not count. An *)
(* antecedent fails at once in the same way when its bound variables are     *)
(* free in a hypothesis that is sure to reach it, as GENL would then make it *)
(* fail.                                                                    *)
(* ------------------------------------------------------------------------- *)

type simp_frame_mode = Simp_retry | Simp_skip | Simp_barrier;;

exception Simp_abandon of (term list * term list * simp_frame_mode) * term list;;

let ONCE_DEPTH_SQCONV,DEPTH_SQCONV,REDEPTH_SQCONV,
    TOP_DEPTH_SQCONV,TOP_SWEEP_SQCONV =
  let frames = ref ([]:(term list * term list * simp_frame_mode) list) in
  let within f g x =
    let old = !frames in
    frames := f::old;
    try let y = g x in frames := old; y
    with e -> frames := old; raise e in
  let barrier = ([],[],Simp_barrier) in
  let commit th =
    let hs = hyp th in
    if hs = [] then () else
    let rec scan inner fs =
      match fs with
        [] -> ()
      | ((vs,cxts,mode) as f)::ofs ->
          let inner' = cxts @ inner in
          if exists (fun h -> exists (fun v -> vfree_in v h) vs &&
                              not(exists (aconv h) inner')) hs
          then (if mode = Simp_skip then failwith "bound variable in hypothesis"
                else raise (Simp_abandon(f,hs)))
          else if mode = Simp_barrier then () else scan inner' ofs in
    scan [] (!frames) in
  let nonlooping th =
    let l,r = dest_eq(rand(concl th)) in
    let matchable = can o term_match (freesl(hyp th)) in
    not(free_in l r) &&
    (not(matchable l r && matchable r l) || term_order l r) in
  let IMP_REWRITES_CONV strat (Simpset(net,prover,provers,rewmaker) as ss) lev
                        pconvs tm =
    tryfind (fun (n,cnv) ->
      if n >= 4 then fail() else
      let th = cnv tm in
      let etm = concl th in
      if is_eq etm then (commit th; th) else
      if lev <= 0 then failwith "IMP_REWRITES_CONV: Too deep" else
      let cnd = lhand etm in
      let mvs = subtract (frees cnd) (union (frees tm) (freesl(hyp th))) in
      let th' =
        if mvs = [] then th else
        let th1 =
          try INSTANTIATE (within barrier (find_witnesses provers mvs) cnd) th
          with Failure _ -> th in
        if nonlooping th1 then th1
        else if th1 != th && nonlooping th then th
        else failwith "IMP_REWRITES_CONV: looping instance" in
      let cth = within barrier (prover strat ss (lev-1)) (lhand(concl th')) in
      let th'' = MP th' cth in
      commit th''; th'') pconvs in
  let dest_antecedent ant =
    let avs,bod = strip_forall ant in
    try avs,None,dest_eq bod with Failure _ ->
    let cxt,deq = dest_imp bod in avs,Some cxt,dest_eq deq in
  let safe_antecedents th =
    let ants = fst(splitlist dest_imp (concl th)) in
    let rhss = map (fun a -> let avs,_,(_,t') = dest_antecedent a in
                             if avs = [] && is_var t' then t' else fail())
                   ants in
    length(setify rhss) = length rhss in
  let rec RUN_SUB_CONV strat ss lev safe triv th =
    let tm = concl th in
    if is_imp tm then
      let avs,cxto,(t,t') = dest_antecedent(lhand tm) in
      let ss',mk_fun,cxts =
        match cxto with
          None -> ss,I,[]
        | Some cxt -> AUGMENT_SIMPSET (ASSUME cxt) ss,DISCH cxt,[cxt] in
      let f = (avs,cxts,if safe then Simp_retry else Simp_barrier) in
      let eth,triv' =
        try within f (fun t -> try strat ss' lev t,false
                               with Failure _ -> REFL t,triv) t
        with Simp_abandon(f',_) when f' == f ->
          failwith "RUN_SUB_CONV: bound variable free in a hypothesis" in
      let eth' = GENL avs (mk_fun eth) in
      let th' = if is_var t' then INST [rand(concl eth),t'] th
                else GEN_PART_MATCH lhand th (concl eth') in
      let th'' = MP th' eth' in
      RUN_SUB_CONV strat ss lev safe triv' th''
    else if triv then fail() else th in
  let GEN_SUB_CONV strat ss lev pconvs tm =
    try tryfind (fun (n,cnv) ->
          if n < 4 then fail() else
          let th = cnv tm in
          let safe = can safe_antecedents th in
          let th' = RUN_SUB_CONV strat ss lev safe true th in
          commit th'; th') pconvs
    with Failure _ ->
        if is_comb tm then
          let l,r = dest_comb tm in
          try let th1 = strat ss lev l in
              try let th2 = strat ss lev r in MK_COMB(th1,th2)
              with Failure _ -> AP_THM th1 r
          with Failure _ -> AP_TERM l (strat ss lev r)
        else if is_abs tm then
          let v,bod = dest_abs tm in
          let via_fresh avoid =
            let avoid =
              itlist (fun (_,cxts,_) acc -> cxts @ acc) (!frames) avoid in
            let rec fresh avoid n =
              let gv = mk_genvar(genvar_index avoid,type_of v) in
              let f = ([gv],[],if n = 0 then Simp_skip else Simp_retry) in
              let again hyps =
                if n = 0 then failwith "GEN_SUB_CONV: no fresh variable"
                else fresh (avoid @ hyps) (n - 1) in
              try let th = within f (strat ss lev) (vsubst[gv,v] bod) in
                  (try ABS gv th with Failure _ -> again (hyp th))
              with Simp_abandon(f',hyps) when f' == f -> again hyps in
            let gth = fresh avoid 2 in
            let gtm = concl gth in
            let l,r = dest_eq gtm in
            let v' = variant (frees gtm) v in
            let l' = alpha v' l and r' = alpha v' r in
            EQ_MP (ALPHA gtm (mk_eq(l',r'))) gth in
          let f = ([v],[],Simp_retry) in
          let th =
            try let th = within f (strat ss lev) bod in
                (try ABS v th with Failure _ -> via_fresh (bod::hyp th))
            with Simp_abandon(f',hyps) when f' == f -> via_fresh (bod::hyps) in
          commit th; th
        else failwith "GEN_SUB_CONV" in
  let rec ONCE_DEPTH_SQCONV
       (Simpset(net,prover,provers,rewmaker) as ss) lev tm =
    let pconvs = lookup tm net in
    try IMP_REWRITES_CONV ONCE_DEPTH_SQCONV ss lev pconvs tm
    with Failure _ ->
        GEN_SUB_CONV ONCE_DEPTH_SQCONV ss lev pconvs tm in
  let rec DEPTH_SQCONV (Simpset(net,prover,provers,rewmaker) as ss) lev tm =
    let pconvs = lookup tm net in
    try let th1 = GEN_SUB_CONV DEPTH_SQCONV ss lev pconvs tm in
        let tm1 = rand(concl th1) in
        let pconvs1 = lookup tm1 net in
        try TRANS th1 (IMP_REWRITES_CONV DEPTH_SQCONV ss lev pconvs1 tm1)
        with Failure _ -> th1
    with Failure _ ->
        IMP_REWRITES_CONV DEPTH_SQCONV ss lev pconvs tm in
  let rec REDEPTH_SQCONV (Simpset(net,prover,provers,rewmaker) as ss) lev tm =
    let pconvs = lookup tm net in
    let th =
      try let th1 = GEN_SUB_CONV REDEPTH_SQCONV ss lev pconvs tm in
          let tm1 = rand(concl th1) in
          let pconvs1 = lookup tm1 net in
          try TRANS th1 (IMP_REWRITES_CONV REDEPTH_SQCONV ss lev pconvs1 tm1)
          with Failure _ -> th1
      with Failure _ ->
          IMP_REWRITES_CONV REDEPTH_SQCONV ss lev pconvs tm in
    try let th' = REDEPTH_SQCONV ss lev (rand(concl th)) in
        TRANS th th'
    with Failure _ -> th in
  let rec TOP_DEPTH_SQCONV (Simpset(net,prover,provers,rewmaker) as ss) lev tm =
    let pconvs = lookup tm net in
    try let th1 = IMP_REWRITES_CONV TOP_DEPTH_SQCONV ss lev pconvs tm in
        try TRANS th1 (TOP_DEPTH_SQCONV ss lev (rand(concl th1)))
        with Failure _ -> th1
    with Failure _ ->
    let th1 = GEN_SUB_CONV TOP_DEPTH_SQCONV ss lev pconvs tm in
    let tm1 = rand(concl th1) in
    let pconvs1 = lookup tm1 net in
    (* If no congruence rule is stored for a combination or for the result   *)
    (* of simplifying its operator and operand, then the operator and        *)
    (* operand of the result are already simplified, so only the rewrites at *)
    (* its top are tried. Otherwise the result is simplified again from the  *)
    (* top: a congruence rule may leave a subterm such as the range of a sum *)
    (* alone or give it a new context.                                       *)
    if is_comb tm && forall (fun (n,_) -> n < 4) (pconvs @ pconvs1) then
      try let th2 = IMP_REWRITES_CONV TOP_DEPTH_SQCONV ss lev pconvs1 tm1 in
          try TRANS th1 (TRANS th2 (TOP_DEPTH_SQCONV ss lev (rand(concl th2))))
          with Failure _ -> TRANS th1 th2
      with Failure _ -> th1
    else
      try TRANS th1 (TOP_DEPTH_SQCONV ss lev tm1) with Failure _ -> th1 in
  let rec TOP_SWEEP_SQCONV (Simpset(net,prover,provers,rewmaker) as ss) lev tm =
    let pconvs = lookup tm net in
    try let th1 = IMP_REWRITES_CONV TOP_SWEEP_SQCONV ss lev pconvs tm in
        try let th2 = TOP_SWEEP_SQCONV ss lev (rand(concl th1)) in
            TRANS th1 th2
        with Failure _ -> th1
    with Failure _ -> GEN_SUB_CONV TOP_SWEEP_SQCONV ss lev pconvs tm in
  let shield (strat:strategy) ss lev tm = within barrier (strat ss lev) tm in
  shield ONCE_DEPTH_SQCONV,shield DEPTH_SQCONV,shield REDEPTH_SQCONV,
  shield TOP_DEPTH_SQCONV,shield TOP_SWEEP_SQCONV;;

(* ------------------------------------------------------------------------- *)
(* Maintenence of basic rewrites and conv nets for rewriting.                *)
(* ------------------------------------------------------------------------- *)

let set_basic_rewrites,extend_basic_rewrites,basic_rewrites,
    set_basic_convs,extend_basic_convs,basic_convs,basic_net =
  let rewrites = ref ([]:thm list)
  and conversions = ref ([]:(string*(term*conv))list)
  and conv_net = ref (empty_net: gconv net) in
  let rehash_convnet() =
    conv_net := itlist (net_of_thm true) (!rewrites)
        (itlist (fun (_,(pat,cnv)) -> net_of_conv pat cnv) (!conversions)
                empty_net) in
  let set_basic_rewrites thl =
    let canon_thl = itlist (mk_rewrites false) thl [] in
    (rewrites := canon_thl; rehash_convnet())
  and extend_basic_rewrites thl =
    let canon_thl = itlist (mk_rewrites false) thl [] in
    (rewrites := canon_thl @ !rewrites; rehash_convnet())
  and basic_rewrites() = !rewrites
  and set_basic_convs cnvs =
    (conversions := cnvs; rehash_convnet())
  and extend_basic_convs (name,patcong) =
    (conversions :=
      (name,patcong)::filter(fun (name',_) -> name <> name') (!conversions);
     rehash_convnet())
  and basic_convs() = !conversions
  and basic_net() = !conv_net in
  set_basic_rewrites,extend_basic_rewrites,basic_rewrites,
  set_basic_convs,extend_basic_convs,basic_convs,basic_net;;

(* ------------------------------------------------------------------------- *)
(* Same thing for the default congruences.                                   *)
(* ------------------------------------------------------------------------- *)

let set_basic_congs,extend_basic_congs,basic_congs =
  let congs = ref ([]:thm list) in
  (fun thl -> congs := thl),
  (fun thl -> congs := union' equals_thm thl (!congs)),
  (fun () -> !congs);;

(* ------------------------------------------------------------------------- *)
(* Main rewriting conversions.                                               *)
(* ------------------------------------------------------------------------- *)

let GENERAL_REWRITE_CONV rep (cnvl:conv->conv) (builtin_net:gconv net) thl =
  let thl_canon = itlist (mk_rewrites false) thl [] in
  let final_net = itlist (net_of_thm rep) thl_canon builtin_net in
  cnvl (REWRITES_CONV final_net);;

let GEN_REWRITE_CONV (cnvl:conv->conv) thl =
  GENERAL_REWRITE_CONV false cnvl empty_net thl;;

let PURE_REWRITE_CONV thl =
  GENERAL_REWRITE_CONV true TOP_DEPTH_CONV empty_net thl;;

let REWRITE_CONV thl =
  GENERAL_REWRITE_CONV true TOP_DEPTH_CONV (basic_net()) thl;;

let PURE_ONCE_REWRITE_CONV thl =
  GENERAL_REWRITE_CONV false ONCE_DEPTH_CONV empty_net thl;;

let ONCE_REWRITE_CONV thl =
  GENERAL_REWRITE_CONV false ONCE_DEPTH_CONV (basic_net()) thl;;

(* ------------------------------------------------------------------------- *)
(* Rewriting rules and tactics.                                              *)
(* ------------------------------------------------------------------------- *)

let GEN_REWRITE_RULE cnvl thl = CONV_RULE(GEN_REWRITE_CONV cnvl thl);;

let PURE_REWRITE_RULE thl = CONV_RULE(PURE_REWRITE_CONV thl);;

let REWRITE_RULE thl = CONV_RULE(REWRITE_CONV thl);;

let PURE_ONCE_REWRITE_RULE thl = CONV_RULE(PURE_ONCE_REWRITE_CONV thl);;

let ONCE_REWRITE_RULE thl = CONV_RULE(ONCE_REWRITE_CONV thl);;

let PURE_ASM_REWRITE_RULE thl th =
    PURE_REWRITE_RULE ((map ASSUME (hyp th)) @ thl) th;;

let ASM_REWRITE_RULE thl th =
    REWRITE_RULE ((map ASSUME (hyp th)) @ thl) th;;

let PURE_ONCE_ASM_REWRITE_RULE thl th =
    PURE_ONCE_REWRITE_RULE ((map ASSUME (hyp th)) @ thl) th;;

let ONCE_ASM_REWRITE_RULE thl th =
    ONCE_REWRITE_RULE ((map ASSUME (hyp th)) @ thl) th;;

let GEN_REWRITE_TAC cnvl thl = CONV_TAC(GEN_REWRITE_CONV cnvl thl);;

let PURE_REWRITE_TAC thl = CONV_TAC(PURE_REWRITE_CONV thl);;

let REWRITE_TAC thl = CONV_TAC(REWRITE_CONV thl);;

let PURE_ONCE_REWRITE_TAC thl = CONV_TAC(PURE_ONCE_REWRITE_CONV thl);;

let ONCE_REWRITE_TAC thl = CONV_TAC(ONCE_REWRITE_CONV thl);;

let (PURE_ASM_REWRITE_TAC: thm list -> tactic) =
  ASM PURE_REWRITE_TAC;;

let (ASM_REWRITE_TAC: thm list -> tactic) =
  ASM REWRITE_TAC;;

let (PURE_ONCE_ASM_REWRITE_TAC: thm list -> tactic) =
  ASM PURE_ONCE_REWRITE_TAC;;

let (ONCE_ASM_REWRITE_TAC: thm list -> tactic) =
  ASM ONCE_REWRITE_TAC;;

(* ------------------------------------------------------------------------- *)
(* Simplification functions.                                                 *)
(* ------------------------------------------------------------------------- *)

let GEN_SIMPLIFY_CONV (strat:strategy) ss lev thl =
  let ss' = itlist AUGMENT_SIMPSET thl ss in
  TRY_CONV (strat ss' lev);;

let ONCE_SIMPLIFY_CONV ss = GEN_SIMPLIFY_CONV ONCE_DEPTH_SQCONV ss 1;;

let SIMPLIFY_CONV ss = GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV ss 3;;

(* ------------------------------------------------------------------------- *)
(* Simple but useful default version.                                        *)
(* ------------------------------------------------------------------------- *)

let empty_ss =
  Simpset(empty_net,basic_prover,[satisfy_prover],mk_rewrites true);;

let basic_ss =
  let rewmaker = mk_rewrites true in
  (* The basic net with the basic congruences, made again only when one of *)
  (* them has changed, instead of entering the congruences at every call.  *)
  let cong_net =
    let memo = ref ([],empty_net,empty_net) in
    fun () ->
      let congs = basic_congs() and net = basic_net() in
      let congs0,net0,cnet0 = !memo in
      if congs0 == congs && net0 == net then cnet0 else
      let cnet = itlist net_of_cong congs net in
      (memo := (congs,net,cnet); cnet) in
  fun thl ->
    let cthms = itlist rewmaker thl [] in
    let net' = itlist (net_of_thm true) cthms (cong_net()) in
  Simpset(net',basic_prover,[satisfy_prover],rewmaker);;

let SIMP_CONV thl = SIMPLIFY_CONV (basic_ss []) thl;;

let PURE_SIMP_CONV thl = SIMPLIFY_CONV empty_ss thl;;

let ONCE_SIMP_CONV thl = ONCE_SIMPLIFY_CONV (basic_ss []) thl;;

let SIMP_RULE thl = CONV_RULE(SIMP_CONV thl);;

let PURE_SIMP_RULE thl = CONV_RULE(PURE_SIMP_CONV thl);;

let ONCE_SIMP_RULE thl = CONV_RULE(ONCE_SIMP_CONV thl);;

let SIMP_TAC thl = CONV_TAC(SIMP_CONV thl);;

let PURE_SIMP_TAC thl = CONV_TAC(PURE_SIMP_CONV thl);;

let ONCE_SIMP_TAC thl = CONV_TAC(ONCE_SIMP_CONV thl);;

let ASM_SIMP_TAC = ASM SIMP_TAC;;

let PURE_ASM_SIMP_TAC = ASM PURE_SIMP_TAC;;

let ONCE_ASM_SIMP_TAC = ASM ONCE_SIMP_TAC;;

(* ------------------------------------------------------------------------- *)
(* Abbreviation tactics.                                                     *)
(* ------------------------------------------------------------------------- *)

let ABBREV_TAC tm =
  let cvs,t = dest_eq tm in
  let v,vs = strip_comb cvs in
  let rs = list_mk_abs(vs,t) in
  let eq = mk_eq(rs,v) in
  let th1 = itlist (fun v th -> CONV_RULE(LAND_CONV BETA_CONV) (AP_THM th v))
                   (rev vs) (ASSUME eq) in
  let th2 = SIMPLE_CHOOSE v (SIMPLE_EXISTS v (GENL vs th1)) in
  let th3 = PROVE_HYP (EXISTS(mk_exists(v,eq),rs) (REFL rs)) th2 in
  fun (asl,w as gl) ->
    let avoids = itlist (union o frees o concl o snd) asl (frees w) in
    if mem v avoids then failwith "ABBREV_TAC: variable already used" else
    CHOOSE_THEN
     (fun th -> RULE_ASSUM_TAC(PURE_ONCE_REWRITE_RULE[th]) THEN
                PURE_ONCE_REWRITE_TAC[th] THEN
                ASSUME_TAC th)
     th3 gl;;

let EXPAND_TAC s = FIRST_ASSUM(SUBST1_TAC o SYM o
  check((=) s o fst o dest_var o rhs o concl)) THEN BETA_TAC;;
