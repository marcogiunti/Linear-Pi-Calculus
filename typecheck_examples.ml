(* Tests of the algorithmic type checker extracted from type_checker.v.
   Run with:
     ocamlc -w -a -c type_checker.ml && ocaml type_checker.cmo typecheck_examples.ml
   Compiling type_checker.v also extracts type_checker.mli; if that file is
   present, remove it first, or compile it before type_checker.ml. *)
open Type_checker

let nil = DZero
let ( ||| ) p q = DPar (p, q)
let nu (a1, a2) p = DNu (a1, a2, p)
let out (u1, u2) (v1, v2) p = DOut (u1, u2, v1, v2, p)
let inp (u1, u2) (x1, x2) p = DInp (u1, u2, x1, x2, p)
let bang (u1, u2) (x1, x2) p = DBang (u1, u2, x1, x2, p)
let chan m p t = Chan (m, p, t)

(* free and restricted names *)
let d = (6, 6) and s = (7, 7) and hello = (10, 10)
let p1 = (11, 11) and p2 = (12, 12) and p3 = (13, 13) and r = (17, 17)
(* bound names *)
let x = (9, 1) and w = (8, 1) and y = (7, 1)

let failures = ref 0
let check title g p expected =
  let got = typecheck g p in
  Printf.printf "%-60s %s%s\n" title (if got then "typed" else "rejected")
    (if got = expected then "" else "   <-- UNEXPECTED");
  if got <> expected then incr failures

let printer = chan Lin Out Top
let g = [((d, Vis), chan Un Io (chan Un Out printer));
         ((s, Hid), chan Un Io printer);
         ((r, Hid), chan Un Io (chan Un Io printer));
         ((hello, Vis), Top);
         ((p1, Vis), chan Lin Io Top); ((p2, Vis), chan Lin Io Top); ((p3, Vis), chan Lin Io Top)]

let repl_out u v = nu r (out r v nil ||| bang r w (out u v nil ||| out r w nil))
let spooler = nu s (repl_out d s ||| bang s x (out x hello nil))
let client p = inp d x (out x p nil ||| inp p y nil)
let system = spooler ||| (client p1 ||| (client p2 ||| client p3))

let () =
  print_endline "== Linear printer spooler ==";
  check "S | (C1 | (C2 | C3))" g system true;
  (* environments with only some of the printers *)
  let only ps = List.filter (fun ((n, _), _) -> not (List.mem n [p1; p2; p3]) || List.mem n ps) g in
  check "S | C1, with only p1" (only [p1]) (spooler ||| client p1) true;
  check "S alone, with no printers" (only []) spooler true;
  check "S alone, with p1 unused" (only [p1]) spooler false;
  check "S | (C1 | C1): p1 sent twice" (only [p1]) (spooler ||| (client p1 ||| client p1)) false;
  check "spooler printing twice: *s?x.(x!hello | x!hello)" (only [p1])
    (nu s (repl_out d s ||| bang s x (out x hello nil ||| out x hello nil)) ||| client p1) false;
  check "client keeping no input end: d?x.x!p1" (only [p1])
    (spooler ||| inp d x (out x p1 nil)) false;
  check "client reading on s: d?x.x?y" (only [])
    (spooler ||| inp d x (inp x y nil)) false;
  check "replicated client: *d?x.(x!p1 | p1?y)" (only [p1])
    (spooler ||| bang d x (out x p1 nil ||| inp p1 y nil)) false;
  check "spooler without restriction on s" (only [p1])
    (repl_out d s ||| bang s x (out x hello nil) ||| client p1) false;

  print_endline "\n== Printer spooler with jobs of base type (first version) ==";
  let pr = (16, 16) and j1 = (10, 10) and j2 = (11, 11) and j3 = (12, 12) in
  let g1 = [((d, Vis), chan Un Io (chan Un Out Top));
            ((s, Hid), chan Un Io Top);
            ((r, Hid), chan Un Io (chan Un Io Top));
            ((pr, Vis), chan Un Io Top);
            ((j1, Vis), Top); ((j2, Vis), Top); ((j3, Vis), Top)] in
  let spooler1 = nu s (repl_out d s ||| bang s x (out pr x nil)) in
  let client1 j = inp d x (out x j nil) in
  check "S | (C1 | (C2 | C3))" g1 (spooler1 ||| (client1 j1 ||| (client1 j2 ||| client1 j3))) true;

  print_endline "\n== Linear communication ==";
  let a = (1, 1) and v = (2, 2) in
  let ga p = [((a, Vis), chan Lin p Top); ((v, Vis), Top)] in
  check "a!v | a?x" (ga Io) (out a v nil ||| inp a x nil) true;
  check "a!v | a?x | a!v" (ga Io) (out a v nil ||| inp a x nil ||| out a v nil) false;
  (* typable: TOutL leaves a : lin inp to the continuation *)
  check "a!v.a?x (both ends in sequence)" (ga Io) (out a v (inp a x nil)) true;
  check "a!v alone" (ga Io) (out a v nil) false;
  check "a!v alone, a output only" (ga Out) (out a v nil) true;
  check "*b?x.a!v with a linear" (((( 3, 3), Vis), chan Un Io Top) :: ga Out)
    (bang (3, 3) x (out a v nil)) false;

  if !failures = 0 then print_endline "\nAll checks behaved as expected."
  else (Printf.printf "\n%d check(s) did not behave as expected.\n" !failures; exit 1)
