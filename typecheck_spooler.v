(** The linear printer spooler is well typed: a consequence of the soundness
    of the algorithmic type checker (type_checker.v), by computation. *)

From Stdlib Require Import List.
Require Import pi_syntax type_system type_system_rules type_checker.
Import ListNotations.

Definition nu (a : nat * nat) p := dNu (fst a) (snd a) p.
Definition outp (u v : nat * nat) p := dOut (fst u) (snd u) (fst v) (snd v) p.
Definition inpp (u x : nat * nat) p := dInp (fst u) (snd u) (fst x) (snd x) p.
Definition bang (u x : nat * nat) p := dBang (fst u) (snd u) (fst x) (snd x) p.

(* free and restricted names *)
Definition d := (6, 6).
Definition s := (7, 7).
Definition hello := (10, 10).
Definition p1 := (11, 11).
Definition p2 := (12, 12).
Definition p3 := (13, 13).
Definition r := (17, 17).
(* bound names *)
Definition x := (9, 1).
Definition w := (8, 1).
Definition y := (7, 1).

Definition printer := Chan lin out Top.

Definition env : typeEnv :=
  [ (d, vis, Chan un io (Chan un out printer));
    (s, hid, Chan un io printer);
    (r, hid, Chan un io (Chan un io printer));
    (hello, vis, Top);
    (p1, vis, Chan lin io Top); (p2, vis, Chan lin io Top); (p3, vis, Chan lin io Top) ].

(** [!u<v>], encoded with a trigger on the private channel [r]. *)
Definition repl_out u v := nu r (dPar (outp r v dZero) (bang r w (dPar (outp u v dZero) (outp r w dZero)))).

Definition spooler := nu s (dPar (repl_out d s) (bang s x (outp x hello dZero))).
Definition client p := inpp d x (dPar (outp x p dZero) (inpp p y dZero)).
Definition system := dPar spooler (dPar (client p1) (dPar (client p2) (client p3))).

Theorem spooler_typed pf : typeCheck env pf system.
Proof. apply typecheck_sound. vm_compute. reflexivity. Qed.
