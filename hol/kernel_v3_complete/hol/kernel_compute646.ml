(* SPDX-License-Identifier: Apache-2.0. Copyright 2026 Fawad Haider.
   SOURCE ONLY / UNCOMPILED. Theorem-producing evaluation infrastructure.
   See ../API646.txt. No native logical verdict, axiom or expected-answer input. *)
needs "compute.ml";;
needs "calc_num.ml";;

module Kernel_compute646 : sig
  type t
  exception Invalid_equations of string
  exception Undecided of string
  val create : ?conversions:(term * int * conv) list -> thm list -> t
  val numeral_step : thm list -> conv
  val boolean : t -> term -> bool * thm
  val numeral : t -> term -> term * thm
end = struct
  type t = { compset : Compute.compset }
  exception Invalid_equations of string
  exception Undecided of string

  type numeral_pos = int * (string * int * int) option

  type numeral_rule = {
    head : term;
    head_name : string;
    arity : int;
    positions : numeral_pos list;
    rewr : term -> thm
  }

  let zero_tm = mk_small_numeral 0

  let num_conv_cache : (int, thm) Hashtbl.t = Hashtbl.create 4096

  let fast_num_CONV tm =
    let n = dest_numeral tm in
    if Num.is_integer_num n then
      let k = Num.int_of_num n in
      if k > 0 && k < 65536 then
        try Hashtbl.find num_conv_cache k
        with Not_found ->
          let th = num_CONV tm in
          Hashtbl.add num_conv_cache k th;
          th
      else num_CONV tm
    else num_CONV tm

  let rec conjuncts th =
    if hyp th <> [] then raise (Invalid_equations "theorem has hypotheses");
    if is_forall (concl th) then conjuncts (SPEC_ALL th)
    else if is_conj (concl th) then
      conjuncts (CONJUNCT1 th) @ conjuncts (CONJUNCT2 th)
    else [th]

  (* Constructor distinctness may be supplied as a proved negation. These
     conversions derive equations; they do not assume their propositions. *)
  let equation th =
    let eq = if is_eq (concl th) then th
      else if is_neg (concl th) then EQF_INTRO th else EQT_INTRO th in
    let left,right = dest_eq (concl eq) in
    let head,_ = strip_comb left in
    if not (is_const head) then
      raise (Invalid_equations "left-hand side has no constant head");
    let variables = frees left in
    if not (List.for_all (fun v -> List.exists (aconv v) variables) (frees right))
    then raise (Invalid_equations "right-hand side has an unbound variable");
    eq

  let equations ths = List.map equation (List.concat (List.map conjuncts ths))

  let successor_variable tm =
    match strip_comb tm with
    | head,[n] when is_const head && fst (dest_const head) = "SUC" -> is_var n
    | _ -> false

  let numeral_rules allow_nested eqs =
    List.fold_right (fun eq rest ->
      let head,args = strip_comb (lhs (concl eq)) in
      let positions = List.concat (List.mapi (fun i arg ->
        if successor_variable arg then [(i, None)]
        else if allow_nested then
          let ih, iargs = strip_comb arg in
          if is_const ih && iargs <> [] then
            let ih_name = fst (dest_const ih) in
            let iar = List.length iargs in
            List.filter_map (fun (j, ia) ->
              if successor_variable ia then Some (i, Some (ih_name, iar, j)) else None)
              (List.mapi (fun j ia -> j, ia) iargs)
          else []
        else []) args) in
      if positions = [] then rest else
        (let rewr = PART_MATCH (fun t -> fst (dest_eq t)) eq in
         {head=head;head_name=fst (dest_const head);arity=List.length args;
          positions=positions;rewr=rewr} :: rest))
      eqs []

  let rec argument_conversion arity index conversion =
    if index < 0 || index >= arity then failwith "numeral argument index";
    if index = arity - 1 then RAND_CONV conversion
    else RATOR_CONV (argument_conversion (arity - 1) index conversion)

  let expand_argument arity pos args tm =
    match pos with
    | index, None ->
        let arg = List.nth args index in
        if is_numeral arg then
          if aconv arg zero_tm then failwith "zero cannot match successor"
          else argument_conversion arity index fast_num_CONV tm
        else REFL tm
    | outer_i, Some (inner_name, inner_arity, inner_j) ->
        let outer_arg = List.nth args outer_i in
        let ih, iargs = strip_comb outer_arg in
        if not (is_const ih) || fst (dest_const ih) <> inner_name
           || List.length iargs <> inner_arity then failwith "nested head/arity";
        let iarg = List.nth iargs inner_j in
        if is_numeral iarg then
          if aconv iarg zero_tm then failwith "zero cannot match successor"
          else argument_conversion arity outer_i
                 (argument_conversion inner_arity inner_j fast_num_CONV) tm
        else REFL tm

  let apply_rule rule tm =
    let head,args = strip_comb tm in
    if not (is_const head) || fst (dest_const head) <> rule.head_name
       || List.length args <> rule.arity then failwith "numeral rule head/arity";
    let expanded = List.fold_left (fun th position ->
      let cur = rhs (concl th) in
      let _, cur_args = strip_comb cur in
      let step = expand_argument rule.arity position cur_args cur in
      if aconv (lhs (concl step)) (rhs (concl step)) then th else TRANS th step)
      (REFL tm) rule.positions in
    (* Immediately consume SUC syntax with the genuine clause. A general
       arithmetic pass here would collapse it back to a binary numeral. *)
    let rewritten = rule.rewr (rhs (concl expanded)) in
    let before,after = dest_eq (concl rewritten) in
    if aconv before after then failwith "numeral clause is reflexive";
    let th = TRANS expanded rewritten in
    let left,right = dest_eq (concl th) in
    if hyp th <> [] || not (aconv left tm) || aconv left right then
      failwith "numeral rule produced no valid progress";
    th

  let rec try_rules rules tm = match rules with
    | [] -> failwith "no matching numeral recursion equation"
    | rule::rest ->
        try apply_rule rule tm with Failure _ -> try_rules rest tm

  let numeral_step ths = try_rules (numeral_rules false (equations ths))

  let checked_conversion conversion tm =
    let th = conversion tm in
    if hyp th <> [] || not (is_eq (concl th)) then
      failwith "attached conversion did not return an unconditional equation";
    let left,right = dest_eq (concl th) in
    if not (aconv left tm) || aconv left right then
      failwith "attached conversion has wrong input or no progress";
    let variables = frees tm in
    if not (List.for_all (fun v -> List.exists (aconv v) variables) (frees right))
    then failwith "attached conversion introduced a free variable";
    th

  (* Stock ind_types.ml registers MATCH_ONEPATTERN_CONV before
     MATCH_SEQPATTERN_CONV in basic_convs (), causing every _SEQPATTERN match
     to fail through MATCH_ONEPATTERN_CONV first. Dispatch O(1) by pattern head
     and loop through _SEQPATTERN steps in OCaml via TRANS so Compute.from_term
     is never re-run on intermediate _MATCH chains. *)
  let find_basic_conv name =
    try Some (snd (snd (List.find (fun (n, _) -> n = name) (basic_convs ()))))
    with Not_found -> None

  let make_smart_match_conv () =
    match find_basic_conv "MATCH_SEQPATTERN_CONV", find_basic_conv "MATCH_ONEPATTERN_CONV" with
    | Some seq_c, Some one_c ->
        let step tm =
          match strip_comb tm with
          | head, [_; pat] when is_const head && fst (dest_const head) = "_MATCH" ->
              let ph, _ = strip_comb pat in
              if is_const ph && fst (dest_const ph) = "_SEQPATTERN" then seq_c tm
              else one_c tm
          | _ -> failwith "smart_match_conv" in
        Some (fun tm ->
          let th0 = step tm in
          let rec loop th =
            let r = rhs (concl th) in
            match strip_comb r with
            | head, [_; _] when is_const head && fst (dest_const head) = "_MATCH" ->
                (try
                   let th1 = step r in
                   if aconv r (rhs (concl th1)) then th else loop (TRANS th th1)
                 with Failure _ -> th)
            | _ -> th in
          loop th0)
    | _ -> None

  (* Generic theorem-producing deforestation of large lambda-bearing method
     records (such as L4KMethods543 produced by l4_checker_mode597 and updated
     by l4_inference_only543). Instead of constructing a multi-lambda record
     containing repeated copies of the full environment, each projection is
     fused directly onto the builder/updater equations via genuine LCF proofs. *)
  let all_distinct_vars xs =
    let rec check seen = function
      | [] -> true
      | v :: rest ->
          is_var v && not (List.exists (aconv v) seen) && check (v :: seen) rest in
    check [] xs

  let var_index v xs =
    let rec go i = function
      | [] -> None
      | x :: rest -> if aconv v x then Some i else go (i + 1) rest in
    go 0 xs

  let deforest_method_records eqs =
    (* 1. Collect single-argument record projection rules: proj (K x1..xn) = x_i *)
    let proj_by_ctor : (string, (int * term * thm) list) Hashtbl.t = Hashtbl.create 16 in
    let ctor_arity : (string, int * string) Hashtbl.t = Hashtbl.create 16 in
    List.iter (fun eq ->
      let left, right = dest_eq (concl eq) in
      match strip_comb left with
      | proj_h, [rec_pat] when is_const proj_h && is_var right ->
          let ctor_h, pat_vars = strip_comb rec_pat in
          let n = List.length pat_vars in
          if is_const ctor_h && n >= 4 && all_distinct_vars pat_vars then
            (match var_index right pat_vars with
             | Some idx ->
                 (try
                    let tyname, _ = dest_type (type_of rec_pat) in
                    let cname = fst (dest_const ctor_h) in
                    Hashtbl.replace ctor_arity cname (n, tyname);
                    let cur = try Hashtbl.find proj_by_ctor cname with Not_found -> [] in
                    if not (List.exists (fun (i, p, _) -> i = idx && aconv p proj_h) cur) then
                      Hashtbl.replace proj_by_ctor cname ((idx, proj_h, eq) :: cur)
                  with Failure _ -> ())
             | None -> ())
      | _ -> ()) eqs;
    (* Keep only constructors whose full projection set is available and
       whose inductive type has a single constructor. *)
    let valid_ctors : (string, int * string * (int * term * thm) list) Hashtbl.t =
      Hashtbl.create 8 in
    Hashtbl.iter (fun cname (n, tyname) ->
      let projs = try Hashtbl.find proj_by_ctor cname with Not_found -> [] in
      let distinct_idxs =
        List.fold_left (fun acc (i, _, _) -> if List.mem i acc then acc else i :: acc) [] projs in
      let single_ctor =
        try let k, _, _ = assoc tyname !inductive_type_store in k = 1
        with Failure _ -> false in
      if single_ctor && List.length distinct_idxs = n then
        Hashtbl.replace valid_ctors cname (n, tyname, projs)) ctor_arity;
    if Hashtbl.length valid_ctors = 0 then eqs
    else
      (* Group equations by LHS head constant name *)
      let by_head : (string, thm list) Hashtbl.t = Hashtbl.create 256 in
      List.iter (fun eq ->
        let h, _ = strip_comb (lhs (concl eq)) in
        let nm = fst (dest_const h) in
        let cur = try Hashtbl.find by_head nm with Not_found -> [] in
        Hashtbl.replace by_head nm (eq :: cur)) eqs;
      (* Identify record builders (all clauses construct K with >= 3 lambdas)
         and record updaters (single clause u (K x1..xn) = K x_{p1}..x_{pn}). *)
      let drop_heads : (string, unit) Hashtbl.t = Hashtbl.create 8 in
      let fused_extra : thm list ref = ref [] in
      Hashtbl.iter (fun cname (n, tyname, projs) ->
        let proj_of_idx idx =
          let _, ph, pth = List.find (fun (i, _, _) -> i = idx) projs in
          (ph, pth) in
        let has_lambda_builder = ref false in
        (* First pass: find lambda-bearing builders for cname *)
        Hashtbl.iter (fun hname heqs ->
          let all_build_c = List.for_all (fun eq ->
            let left, right = dest_eq (concl eq) in
            let _, largs = strip_comb left in
            let rh, rargs = strip_comb right in
            is_const rh && fst (dest_const rh) = cname && List.length rargs = n &&
            not (List.exists (fun a ->
              let ah, _ = strip_comb a in is_const ah && fst (dest_const ah) = cname) largs)) heqs in
          let some_many_lams = List.exists (fun eq ->
            let _, rargs = strip_comb (rhs (concl eq)) in
            List.length (List.filter is_abs rargs) >= 3) heqs in
          if all_build_c && some_many_lams then begin
            try
              let newly_proved = List.concat (List.map (fun eq ->
                List.map (fun (_, proj_h, proj_th) ->
                  let th1 = AP_TERM proj_h eq in
                  let th2 = REWR_CONV proj_th (rhs (concl th1)) in
                  let fused = TRANS th1 th2 in
                  let strict = Compute.strictify_thm fused in
                  if hyp strict <> [] then failwith "fused hyp";
                  strict) projs) heqs) in
              has_lambda_builder := true;
              Hashtbl.replace drop_heads hname ();
              fused_extra := newly_proved @ !fused_extra
            with Failure _ -> ()
          end) by_head;
        (* Second pass: if cname is a deforested lambda record, also deforest
           field-permuting updaters u (K x1..xn) = K x_{p1}..x_{pn}. *)
        if !has_lambda_builder then
          Hashtbl.iter (fun hname heqs ->
            match heqs with
            | [eq] ->
                (let left, right = dest_eq (concl eq) in
                 match strip_comb left with
                 | uh, [pat] when is_const uh ->
                     let ph, pvars = strip_comb pat in
                     let rh, rargs = strip_comb right in
                     if is_const ph && fst (dest_const ph) = cname &&
                        List.length pvars = n && all_distinct_vars pvars &&
                        is_const rh && fst (dest_const rh) = cname &&
                        List.length rargs = n &&
                        List.for_all (fun r -> is_var r && var_index r pvars <> None) rargs
                     then begin
                       try
                         let m_var = mk_var ("_m", type_of pat) in
                         let proj_thms = List.map (fun (_, _, pt) -> pt) projs in
                         let cases_thm = cases tyname in
                         let newly_proved = List.map (fun (idx, proj_h, _) ->
                           let src_var = List.nth rargs idx in
                           let src_idx = match var_index src_var pvars with
                             | Some j -> j | None -> failwith "src_idx" in
                           let src_proj_h, _ = proj_of_idx src_idx in
                           let goal = mk_eq (mk_comb (proj_h, mk_comb (uh, m_var)),
                                             mk_comb (src_proj_h, m_var)) in
                           let th = prove (goal,
                             STRUCT_CASES_TAC (ISPEC m_var cases_thm) THEN
                             REWRITE_TAC (eq :: proj_thms)) in
                           if hyp th <> [] then failwith "upd hyp";
                           th) projs in
                         Hashtbl.replace drop_heads hname ();
                         fused_extra := newly_proved @ !fused_extra
                       with Failure _ -> ()
                     end
                 | _ -> ())
            | _ -> ()) by_head) valid_ctors;
      if Hashtbl.length drop_heads = 0 then eqs
      else
        let kept = List.filter (fun eq ->
          let h, _ = strip_comb (lhs (concl eq)) in
          not (Hashtbl.mem drop_heads (fst (dest_const h)))) eqs in
        kept @ !fused_extra

  let create ?(conversions=[]) ths =
    let eqs0 = equations ths in
    let eqs = deforest_method_records eqs0 in
    let rules = numeral_rules true eqs in
    let cs = Compute.basic_compset () in
    num_compute_add_convs cs;
    let let_c = parse_term "LET:(A->B)->A->B" in
    let match_c = parse_term "_MATCH:A->(A->B->bool)->B" in
    Compute.scrub_const cs let_c;
    Compute.add_thms [Compute.strictify_thm LET_DEF; LET_END_DEF] cs;
    Compute.set_skip cs (parse_term "COND:bool->A->A->A") (Some 1);
    Compute.set_skip cs (parse_term "(/\\):bool->bool->bool") (Some 1);
    Compute.set_skip cs (parse_term "(\\/):bool->bool->bool") (Some 1);
    Compute.set_skip cs (parse_term "(==>):bool->bool->bool") (Some 1);
    Compute.set_skip cs match_c (Some 1);
    (match make_smart_match_conv () with
     | Some smart_c ->
         Compute.scrub_const cs match_c;
         Compute.add_conv (match_c, 2, smart_c) cs
     | None -> ());
    List.iter (fun (head,arity,conversion) ->
      if not (is_const head) || arity < 0 then
        raise (Invalid_equations "invalid conversion head or arity");
      Compute.add_conv (head,arity,checked_conversion conversion) cs) conversions;
    Compute.add_thms eqs cs;
    (* One conversion per exact head/arity; failed pattern matches leave the
       stock rewrite alternatives available. No global compset is changed. *)
    let keys = List.fold_left (fun keys rule ->
      if List.exists (fun (head,arity) -> head = rule.head && arity = rule.arity) keys
      then keys else (rule.head,rule.arity)::keys) [] rules in
    List.iter (fun (head,arity) ->
      let selected = List.filter (fun rule ->
        rule.head = head && rule.arity = arity) rules in
      Compute.add_conv (head,arity,try_rules selected) cs) keys;
    {compset=cs}

  let compute_closed state query =
    if frees query <> [] then raise (Undecided "query has free term variables");
    let th =
      try Compute.WEAK_CBV_CONV state.compset query
      with Failure message -> raise (Undecided ("conversion failed: " ^ message)) in
    if hyp th <> [] then raise (Undecided "result theorem has hypotheses");
    if frees (concl th) <> [] then raise (Undecided "result theorem is not closed");
    if not (is_eq (concl th)) then raise (Undecided "result is not an equation");
    let left,right = dest_eq (concl th) in
    if not (aconv query left) then raise (Undecided "result concerns another query");
    right,th

  let boolean state query =
    if type_of query <> parse_type "bool" then raise (Undecided "query is not boolean");
    let result,th = compute_closed state query in
    if aconv result (mk_const ("T",[])) then true,th
    else if aconv result (mk_const ("F",[])) then false,th
    else raise (Undecided "boolean computation did not reach a literal")

  let numeral state query =
    if type_of query <> parse_type "num" then raise (Undecided "query is not numeric");
    let result,th = compute_closed state query in
    if is_numeral result then result,th
    else raise (Undecided "numeric computation did not reach a numeral")
end;;
