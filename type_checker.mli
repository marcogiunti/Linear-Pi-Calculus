
val andb : bool -> bool -> bool

val negb : bool -> bool

val snd : ('a1*'a2) -> 'a2



module Nat :
 sig
  val ltb : int -> int -> bool
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val forallb : ('a1 -> bool) -> 'a1 list -> bool

val pair_eq : (int*int) -> (int*int) -> bool

type dproc =
| DZero
| DBang of int * int * int * int * dproc
| DPar of dproc * dproc
| DNu of int * int * dproc
| DInp of int * int * int * int * dproc
| DOut of int * int * int * int * dproc

val max : (int*int) list -> int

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

val pol_eq : pol -> pol -> bool

val mode_eq : mode -> mode -> bool

val type_eq : piType -> piType -> bool

val flag_eq : flag -> flag -> bool

val domain : typeEnv -> (int*int) list

val inB : (int*int) -> (((int*int)*flag)*piType) list -> (flag*piType)*bool

type 'a t = 'a option

val raise : 'a1 t

val tremove : piType -> piType -> piType option

val nodupB : (((int*int)*flag)*piType) list -> bool

val inB0 : (int*int) -> (int*int) list -> bool

val lookup : (int*int) -> typeEnv -> (flag*piType) option

val upd : (int*int) -> flag -> piType -> typeEnv -> typeEnv

val exhausted : piType -> bool

val consB : typeEnv -> bool

val can_out : pol -> bool

val can_inp : pol -> bool

val fresh : (int*int) -> typeEnv -> bool

val close : (int*int) -> typeEnv -> typeEnv option

val unchanged : typeEnv -> typeEnv -> bool

val tc : typeEnv -> dproc -> typeEnv option

val typecheck : typeEnv -> dproc -> bool
