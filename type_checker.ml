
(** val andb : bool -> bool -> bool **)

let andb = (&&)

(** val negb : bool -> bool **)

let negb = not

(** val snd : ('a1*'a2) -> 'a2 **)

let snd = function
| _,y -> y



module Nat =
 struct
  (** val ltb : int -> int -> bool **)

  let ltb = (<)
 end

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| [] -> []
| a::l0 -> (f a)::(map f l0)

(** val forallb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec forallb f = function
| [] -> true
| a::l0 -> andb (f a) (forallb f l0)

(** val pair_eq : (int*int) -> (int*int) -> bool **)

let pair_eq = (=)

type dproc =
| DZero
| DBang of int * int * int * int * dproc
| DPar of dproc * dproc
| DNu of int * int * dproc
| DInp of int * int * int * int * dproc
| DOut of int * int * int * int * dproc

(** val max : (int*int) list -> int **)

let rec max = function
| [] -> 0
| p::t0 -> let _,x = p in let m = max t0 in if Nat.ltb x m then m else x

type pol =
| Empty
| Inp
| Out
| Io

type mode =
| Lin
| Un

type piType =
| Chan of mode * pol * piType
| Top

type flag =
| Hid
| Ill
| Vis

type typeEnv = (((int*int)*flag)*piType) list

(** val pol_eq : pol -> pol -> bool **)

let rec pol_eq p1 p2 =
  match p1 with
  | Empty -> (match p2 with
              | Empty -> true
              | _ -> false)
  | Inp -> (match p2 with
            | Inp -> true
            | _ -> false)
  | Out -> (match p2 with
            | Out -> true
            | _ -> false)
  | Io -> (match p2 with
           | Io -> true
           | _ -> false)

(** val mode_eq : mode -> mode -> bool **)

let rec mode_eq m1 m2 =
  match m1 with
  | Lin -> (match m2 with
            | Lin -> true
            | Un -> false)
  | Un -> (match m2 with
           | Lin -> false
           | Un -> true)

(** val type_eq : piType -> piType -> bool **)

let rec type_eq t1 t2 =
  match t1 with
  | Chan (m1, p1, t3) ->
    (match t2 with
     | Chan (m2, p2, t4) ->
       if mode_eq m1 m2
       then if pol_eq p1 p2 then type_eq t3 t4 else false
       else false
     | Top -> false)
  | Top -> (match t2 with
            | Chan (_, _, _) -> false
            | Top -> true)

(** val flag_eq : flag -> flag -> bool **)

let rec flag_eq f1 f2 =
  match f1 with
  | Hid -> (match f2 with
            | Hid -> true
            | _ -> false)
  | Ill -> (match f2 with
            | Ill -> true
            | _ -> false)
  | Vis -> (match f2 with
            | Vis -> true
            | _ -> false)

(** val domain : typeEnv -> (int*int) list **)

let rec domain = function
| [] -> []
| p::t0 -> let p0,_ = p in let x,_ = p0 in x::(domain t0)

(** val inB :
    (int*int) -> (((int*int)*flag)*piType) list -> (flag*piType)*bool **)

let rec inB a = function
| [] -> (Ill,Top),false
| y::m ->
  let y0,t0 = y in
  let b,f = y0 in if pair_eq a b then (f,t0),true else inB a m

type 'a t = 'a option

(** val raise : 'a1 t **)

let raise =
  None

(** val tremove : piType -> piType -> piType option **)

let tremove t1 t2 =
  match t1 with
  | Chan (m, p1, r1) ->
    (match m with
     | Lin ->
       (match t2 with
        | Chan (m0, p2, r2) ->
          (match m0 with
           | Lin ->
             if type_eq r1 r2
             then (match p1 with
                   | Empty -> (match p2 with
                               | Empty -> Some t1
                               | _ -> raise)
                   | Inp ->
                     (match p2 with
                      | Empty -> Some t1
                      | Inp -> Some (Chan (Lin, Empty, r1))
                      | _ -> raise)
                   | Out ->
                     (match p2 with
                      | Empty -> Some t1
                      | Out -> Some (Chan (Lin, Empty, r1))
                      | _ -> raise)
                   | Io ->
                     (match p2 with
                      | Empty -> Some t1
                      | Inp -> Some (Chan (Lin, Out, r1))
                      | Out -> Some (Chan (Lin, Inp, r1))
                      | Io -> Some (Chan (Lin, Empty, r1))))
             else raise
           | Un -> raise)
        | Top -> raise)
     | Un ->
       (match t2 with
        | Chan (m0, p2, r2) ->
          (match m0 with
           | Lin -> raise
           | Un ->
             if type_eq r1 r2
             then (match p1 with
                   | Empty -> (match p2 with
                               | Empty -> Some t1
                               | _ -> raise)
                   | Inp ->
                     (match p2 with
                      | Empty -> Some t1
                      | Inp -> Some t1
                      | _ -> raise)
                   | Out ->
                     (match p2 with
                      | Empty -> Some t1
                      | Out -> Some t1
                      | _ -> raise)
                   | Io -> Some t1)
             else raise)
        | Top -> raise))
  | Top -> (match t2 with
            | Chan (_, _, _) -> raise
            | Top -> Some Top)

(** val nodupB : (((int*int)*flag)*piType) list -> bool **)

let rec nodupB = function
| [] -> true
| p::tl ->
  let p0,_ = p in
  let a,_ = p0 in let _,b = inB a tl in if b then false else nodupB tl

(** val inB0 : (int*int) -> (int*int) list -> bool **)

let rec inB0 n = function
| [] -> false
| h::tl -> (||) (pair_eq n h) (inB0 n tl)

(** val lookup : (int*int) -> typeEnv -> (flag*piType) option **)

let rec lookup n = function
| [] -> None
| p::g' ->
  let p0,t0 = p in
  let m,f = p0 in if pair_eq m n then Some (f,t0) else lookup n g'

(** val upd : (int*int) -> flag -> piType -> typeEnv -> typeEnv **)

let upd n f t0 g =
  map (fun e ->
    let y,t1 = e in
    let m,f0 = y in if pair_eq m n then (m,f),t0 else (m,f0),t1) g

(** val exhausted : piType -> bool **)

let exhausted = function
| Chan (m, p, _) ->
  (match m with
   | Lin -> (match p with
             | Empty -> true
             | _ -> false)
   | Un -> true)
| Top -> true

(** val consB : typeEnv -> bool **)

let consB g =
  forallb (fun e -> let _,t0 = e in exhausted t0) g

(** val can_out : pol -> bool **)

let can_out = function
| Empty -> false
| Inp -> false
| _ -> true

(** val can_inp : pol -> bool **)

let can_inp = function
| Empty -> false
| Out -> false
| _ -> true

(** val fresh : (int*int) -> typeEnv -> bool **)

let fresh x g =
  andb (negb (inB0 x (domain g))) (Nat.ltb (snd x) (max (domain g)))

(** val close : (int*int) -> typeEnv -> typeEnv option **)

let close x = function
| [] -> None
| p::g' ->
  let p0,t0 = p in
  let y,f = p0 in
  (match f with
   | Vis -> if andb (pair_eq y x) (exhausted t0) then Some g' else None
   | _ -> None)

(** val unchanged : typeEnv -> typeEnv -> bool **)

let rec unchanged g g' =
  match g with
  | [] -> (match g' with
           | [] -> true
           | _::_ -> false)
  | p::g0 ->
    let p0,t0 = p in
    let n,f = p0 in
    (match g' with
     | [] -> false
     | p1::g'0 ->
       let p2,t' = p1 in
       let n',f' = p2 in
       andb
         (andb (pair_eq n n')
           ((||) (andb (flag_eq f f') (type_eq t0 t'))
             (andb (flag_eq f Hid) (flag_eq f' Ill))))
         (unchanged g0 g'0))

(** val tc : typeEnv -> dproc -> typeEnv option **)

let rec tc g = function
| DZero -> Some g
| DBang (u1, u2, x1, x2, q) ->
  let u = u1,u2 in
  let x = x1,x2 in
  if negb (fresh x g)
  then None
  else (match lookup u g with
        | Some p0 ->
          let f,p1 = p0 in
          (match f with
           | Vis ->
             (match p1 with
              | Chan (m, pu, tu) ->
                (match m with
                 | Lin -> None
                 | Un ->
                   if can_inp pu
                   then (match tc (((x,Vis),tu)::g) q with
                         | Some g' ->
                           (match close x g' with
                            | Some g'' ->
                              if unchanged g g'' then Some g'' else None
                            | None -> None)
                         | None -> None)
                   else None)
              | Top -> None)
           | _ -> None)
        | None -> None)
| DPar (p1, p2) -> (match tc g p1 with
                    | Some g1 -> tc g1 p2
                    | None -> None)
| DNu (a1, a2, q) ->
  let a = a1,a2 in
  (match lookup a g with
   | Some p0 ->
     let f,t0 = p0 in
     (match f with
      | Hid ->
        (match tc (upd a Vis t0 g) q with
         | Some g' ->
           (match lookup a g' with
            | Some p1 ->
              let f0,t' = p1 in
              (match f0 with
               | Vis -> Some (upd a Ill t' g')
               | _ -> None)
            | None -> None)
         | None -> None)
      | _ -> None)
   | None -> None)
| DInp (u1, u2, x1, x2, q) ->
  let u = u1,u2 in
  let x = x1,x2 in
  if negb (fresh x g)
  then None
  else (match lookup u g with
        | Some p0 ->
          let f,p1 = p0 in
          (match f with
           | Vis ->
             (match p1 with
              | Chan (m, pu, tu) ->
                (match m with
                 | Lin ->
                   (match tremove (Chan (Lin, pu, tu)) (Chan (Lin, Inp, tu)) with
                    | Some t1 ->
                      (match tc (((x,Vis),tu)::(upd u Vis t1 g)) q with
                       | Some g' -> close x g'
                       | None -> None)
                    | None -> None)
                 | Un ->
                   if can_inp pu
                   then (match tc (((x,Vis),tu)::g) q with
                         | Some g' -> close x g'
                         | None -> None)
                   else None)
              | Top -> None)
           | _ -> None)
        | None -> None)
| DOut (u1, u2, v1, v2, q) ->
  let u = u1,u2 in
  let v = v1,v2 in
  if pair_eq u v
  then None
  else (match lookup u g with
        | Some p0 ->
          let f,p1 = p0 in
          (match f with
           | Vis ->
             (match p1 with
              | Chan (m, pu, tu) ->
                (match m with
                 | Lin ->
                   (match lookup v g with
                    | Some p2 ->
                      let f0,tv = p2 in
                      (match f0 with
                       | Vis ->
                         (match tremove (Chan (Lin, pu, tu)) (Chan (Lin, Out,
                                  tu)) with
                          | Some t1 ->
                            (match tremove tv tu with
                             | Some t2 -> tc (upd v Vis t2 (upd u Vis t1 g)) q
                             | None -> None)
                          | None -> None)
                       | _ -> None)
                    | None -> None)
                 | Un ->
                   (match lookup v g with
                    | Some p2 ->
                      let f0,tv = p2 in
                      (match f0 with
                       | Vis ->
                         if can_out pu
                         then (match tremove tv tu with
                               | Some t2 -> tc (upd v Vis t2 g) q
                               | None -> None)
                         else None
                       | _ -> None)
                    | None -> None))
              | Top -> None)
           | _ -> None)
        | None -> None)

(** val algTypeCheck : typeEnv -> dproc -> bool **)

let algTypeCheck g p =
  andb (nodupB g) (match tc g p with
                   | Some g' -> consB g'
                   | None -> false)
