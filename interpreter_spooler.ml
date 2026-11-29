(* A multistep run of the extracted interpreter (interpreter.ml) on the
   printer spooler of Pierce and Sangiorgi (Typing and subtyping for mobile
   processes, MSCS 1996), as revisited by Bugliesi and Giunti (Typed processes
   in untyped contexts, TGC 2005).

   Run it with:

     ocamlc -w -a -c interpreter.ml && ocaml interpreter.cmo interpreter_spooler.ml

   The spooler S owns a private channel s, on which it receives jobs and
   prints them on the free channel pr, and hands s to its clients over the
   public channel d by means of a replicated output, encoded with a trigger
   on the private channel r:

     S   = (nu s)( !d<s> | *s?x.pr!x )
     !d<s> = (nu r)( r!s | *r?w.(d!s | r!w) )
     C_i = d?x.x!j_i                                  (i = 1, 2, 3)

   The run is the one of Table 2 of the paper: each step calls
   [elts g p act tau_arg s] on the result of the previous step, with the
   schedule [s] choosing the interleaving. The script exits with status 1 if
   a step does not behave as expected. *)

open Interpreter

(* Names *)
let d = (6, 6)
let s = (7, 7)
let j1 = (10, 10)
let j2 = (11, 11)
let j3 = (12, 12)
let pr = (16, 16)
let r = (17, 17)
(* Bound names *)
let x = (9, 1)
let w = (8, 1)

let name (n : int * int) =
  if n = d then "d"
  else if n = s then "s"
  else if n = j1 then "j1"
  else if n = j2 then "j2"
  else if n = j3 then "j3"
  else if n = pr then "pr"
  else if n = r then "r"
  else if n = x then "x"
  else if n = w then "w"
  else Printf.sprintf "n%d.%d" (Stdlib.fst n) (Stdlib.snd n)

(* Process constructors on pairs of labels *)
let out (u1, u2) (v1, v2) k = DOut (u1, u2, v1, v2, k)
let inp (u1, u2) (x1, x2) k = DInp (u1, u2, x1, x2, k)
let bang (u1, u2) (x1, x2) k = DBang (u1, u2, x1, x2, k)
let nu (c1, c2) k = DNu (c1, c2, k)
let ( ||| ) p q = DPar (p, q)
let nil = DZero

(* Actions *)
let send (u1, u2) (v1, v2) = AOut (u1, u2, v1, v2)
let recv (u1, u2) (v1, v2) = AIn (u1, u2, v1, v2)
let tau (u1, u2) = ATau (u1, u2)

(* Printers *)
let rec proc = function
  | DZero -> "0"
  | DOut (a1, a2, b1, b2, DZero) ->
      Printf.sprintf "%s!%s" (name (a1, a2)) (name (b1, b2))
  | DOut (a1, a2, b1, b2, k) ->
      Printf.sprintf "%s!%s.%s" (name (a1, a2)) (name (b1, b2)) (proc k)
  | DInp (a1, a2, x1, x2, DZero) ->
      Printf.sprintf "%s?%s" (name (a1, a2)) (name (x1, x2))
  | DInp (a1, a2, x1, x2, k) ->
      Printf.sprintf "%s?%s.%s" (name (a1, a2)) (name (x1, x2)) (proc k)
  | DBang (a1, a2, x1, x2, k) ->
      Printf.sprintf "*%s?%s.%s" (name (a1, a2)) (name (x1, x2)) (proc k)
  | DPar (p, q) -> Printf.sprintf "(%s | %s)" (proc p) (proc q)
  | DNu (c1, c2, k) -> Printf.sprintf "(nu %s)%s" (name (c1, c2)) (proc k)

let action = function
  | AOut (a1, a2, b1, b2) -> Printf.sprintf "%s!%s" (name (a1, a2)) (name (b1, b2))
  | AIn (a1, a2, b1, b2) -> Printf.sprintf "%s?%s" (name (a1, a2)) (name (b1, b2))
  | ATau (a1, a2) -> Printf.sprintf "tau@%s" (name (a1, a2))

let rec schedule = function
  | SLeaf -> "SLeaf"
  | SParL s -> Printf.sprintf "SParL (%s)" (schedule s)
  | SParR s -> Printf.sprintf "SParR (%s)" (schedule s)
  | SComL (s1, s2) -> Printf.sprintf "SComL (%s, %s)" (schedule s1) (schedule s2)
  | SComR (s1, s2) -> Printf.sprintf "SComR (%s, %s)" (schedule s1) (schedule s2)

let flag = function Hid -> "hid" | Ill -> "ill" | Vis -> "vis"

let polarity = function
  | Empty -> "empty"
  | Inp -> "in"
  | Out -> "out"
  | Io -> "io"

let multiplicity = function Lin -> "lin" | Un -> "un"

let rec piType = function
  | Top -> "Top"
  | Chan (m, p, t) ->
      Printf.sprintf "%s %s[%s]" (multiplicity m) (polarity p) (piType t)

let env g =
  let entry ((n, f), t) =
    Printf.sprintf "%s/%s: %s" (name n) (flag f) (piType t) in
  "{" ^ String.concat ", " (List.map entry g) ^ "}"

(* Running the examples *)
type expected = Fires | Stuck

let failures = ref 0

let report expected fired =
  let ok = (expected = Fires) = fired in
  if not ok then incr failures;
  if ok then "" else "   <-- UNEXPECTED"

let step title g p act tau_arg s expected =
  Printf.printf "\n%s\n  env:   %s\n  %s  --%s-->  [%s]\n"
    title (env g) (proc p) (action act) (schedule s);
  match elts g p act tau_arg s with
  | Some (g', p') ->
      Printf.printf "  env':  %s\n  fires: %s%s\n" (env g') (proc p') (report expected true);
      Some (g', p')
  | None ->
      Printf.printf "  stuck%s\n" (report expected false);
      None

let example title g p act tau_arg s expected =
  ignore (step title g p act tau_arg s expected)

let chan m p = Chan (m, p, Top)

let () =
  (* s and r are hidden; d hands out s with the output capability only *)
  let g = [((d, Vis), Chan (Un, Io, chan Un Out));
           ((s, Hid), chan Un Io);
           ((r, Hid), Chan (Un, Io, chan Un Io));
           ((pr, Vis), chan Un Io);
           ((j1, Vis), Top); ((j2, Vis), Top); ((j3, Vis), Top)] in
  let repl_out u v = nu r (out r v nil ||| bang r w (out u v nil ||| out r w nil)) in
  let spooler = nu s (repl_out d s ||| bang s x (out pr x nil)) in
  let client j = inp d x (out x j nil) in
  let p0 = spooler ||| (client j1 ||| (client j2 ||| client j3)) in
  let parl k = SParL k and parr k = SParR k and leaf = SLeaf in
  let coml s1 s2 = SComL (s1, s2) and comr s1 s2 = SComR (s1, s2) in
  let steps = [
    "1. the trigger releases d!s",  tau r,  Some s,  parl (parl (coml leaf leaf));
    "2. client 1 receives s",       tau d,  Some s,  coml (parl (parr (parl (parl leaf)))) (parl leaf);
    "3. client 1 submits j1",       tau s,  Some j1, comr (parl leaf) (parr leaf);
    "4. the spooler prints j1",     send pr j1, None, parl (parr (parl leaf));
    "5. the trigger releases d!s",  tau r,  Some s,  parl (parl (parr (coml (parr leaf) leaf)));
    "6. client 3 receives s",       tau d,  Some s,  coml (parl (parr (parr (parl (parl leaf))))) (parr (parr leaf));
    "7. the trigger releases d!s",  tau r,  Some s,  parl (parl (parr (parr (coml (parr leaf) leaf))));
    "8. client 2 receives s",       tau d,  Some s,  coml (parl (parr (parr (parr (parl (parl leaf)))))) (parr (parl leaf));
    "9. client 3 submits j3",       tau s,  Some j3, comr (parr (parr leaf)) (parr (parr leaf));
    "10. client 2 submits j2",      tau s,  Some j2, comr (parr (parl leaf)) (parr (parr (parr leaf)));
    "11. the spooler prints j3",    send pr j3, None, parl (parr (parr (parl leaf)));
    "12. the spooler prints j2",    send pr j2, None, parl (parr (parr (parr (parl leaf))));
  ] in
  print_endline "== Printer spooler ==";
  ignore (List.fold_left (fun cur (title, act, tau_arg, sch) ->
      match cur with
      | Some (g, p) -> step title g p act tau_arg sch Fires
      | None -> None) (Some (g, p0)) steps);
  if !failures = 0 then print_endline "\nAll steps behaved as expected."
  else begin
    Printf.printf "\n%d step(s) did not behave as expected.\n" !failures;
    exit 1
  end
