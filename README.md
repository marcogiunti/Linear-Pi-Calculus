# Soundness of Typed Transitions in the Linear Pi Calculus

This repository contains the mechanisation accompanying an ongoing submission that extends the paper
*Soundness of Typed Transitions in the Linear Pi Calculus*, published in the proceedings of FORTE 2026
([doi:10.1007/978-3-032-28187-6_7](https://doi.org/10.1007/978-3-032-28187-6_7)). The technical report is in
[report/tech-report.pdf](report/tech-report.pdf).

## Software prerequisite
The repository compiles with Rocq 9.2 (with the Rocq standard library 9.2).

```
opam switch create rocq-9.2 ocaml-base-compiler.5.3.0
opam repo add rocq-released https://rocq-prover.org/opam/released
opam install rocq-core.9.2.0 rocq-stdlib.9.2.0
```

The development was originally written for Coq 8.8.2. [compat.v](compat.v) restores the
Coq 8.8 behaviour that the proofs rely on (the default solver of `intuition`, the hints
registered by the `Omega` library, and a few lemma names removed from the standard library).

A docker artefact of a previous (Coq 8.8.2) version of the repository can be found at [Zenodo](https://doi.org/10.5281/zenodo.13734439);
the artefact does not include the interpreter and [Barendregt's preservation result](barendregt.v).

## Compilation
The compilation is done by executing the command below, and can take around 10 minutes.

```
make
```

## Evaluation
The repository does not contain admissions. The Subject reduction theorem (`sr`) relies only on the standard library axioms `classic` and `eq_rect_eq`,
and `type_safety` relies on those two plus `proof_irrelevance`. The other entries listed by `make validate` below are not used by either theorem. Divergent defining equations of the form T = p[T]^m and P = u!v.P are ruled out
by two theorems, `nonRecTypes` in [semantics.v](semantics.v) and `nonDivergentProcesses_lts` in [right_rules.v](right_rules.v).

The interpreter is sound and complete for `lts` (`elts_sound` in [interpreter.v](interpreter.v) and `elts_complete` in [interpreter_complete.v](interpreter_complete.v)).
The algorithmic type checker decides the type system: `algTypeCheck_correct` in [type_checker_complete.v](type_checker_complete.v) states that,
on an environment without duplicates, `algTypeCheck g p = true` if and only if `typeCheck g pf p`.
Its completeness (`algTypeCheck_complete`) relies on no axioms, and its soundness (`algTypeCheck_sound`) relies only on `classic`.

The transition relation `lts` has left and right rules. The development is carried out on its left-only fragment `ltsL`, and [par_equiv.v](par_equiv.v) and [right_rules.v](right_rules.v) lift the results to `lts`:
`lts_to_left` shows that every `lts` step is an `ltsL` step up to swapping parallel components, swapping preserves typing, and `lts_par_symmetric` checks that the parallel rules are closed under exchanging the two components.

A successful compilation (`make`) indicates that all Lemmas, Propositions, Theorems and Corollaries are Qed by Rocq 9.2.

In addition, you can execute `make validate`, which should return the following output.

```coq
CONTEXT SUMMARY
===============

* Theory: Set is predicative
  
* Theory: Rewrite rules are not allowed
  
* Axioms:
    SR.LibTactics.skip_axiom
    Stdlib.Logic.ProofIrrelevance.proof_irrelevance
    Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep
    Stdlib.Logic.Eqdep.Eq_rect_eq.eq_rect_eq
    Stdlib.Logic.Classical_Prop.classic
  
* Constants/Inductives relying on type-in-type: <none>
  
* Constants/Inductives relying on unsafe (co)fixpoints: <none>
  
* Inductives whose positivity is assumed: <none>
```

## Structure

### Language and type system
* [pi_syntax.v](pi_syntax.v) contains the syntax of the language
* [semantics.v](semantics.v) contains the typed labelled transition system `lts`
* [type_system.v](type_system.v) contains the type algebra of the language
* [type_system_rules.v](type_system_rules.v) contains the type system enforcing linearity (`typeCheck`)

### Main results
* [linear_pi.v](linear_pi.v) contains the Subject reduction theorem for the left-only fragment (Theorem sr_left)
* [par_equiv.v](par_equiv.v) relates `lts` to its left-only fragment `ltsL`
* [right_rules.v](right_rules.v) lifts Subject reduction to the full transition relation (Theorem sr)
* [type_safety.v](type_safety.v) contains the Type safety theorem (Theorem type_safety)
* [barendregt.v](barendregt.v) contains the preservation of Barendregt's convention (Corollary wf_preservation)

### Interpreter
* [interpreter.v](interpreter.v) contains the interpreter, which fires the left and right rules according to a schedule, its soundness for `lts` (Theorem elts_sound), and the code for its extraction in OCaml
* [interpreter_complete.v](interpreter_complete.v) contains the completeness of the interpreter for `lts` (Theorem elts_complete)
* [interpreter.ml](interpreter.ml) contains the extraction in OCaml
* [interpreter.ml.types](interpreter.ml.types) contains the types and values of [interpreter.ml](interpreter.ml)
* [interpreter_examples.ml](interpreter_examples.ml) contains execution examples for [interpreter.ml](interpreter.ml); run them with `ocamlc -w -a -c interpreter.ml && ocaml interpreter.cmo interpreter_examples.ml`
* [interpreter_spooler.ml](interpreter_spooler.ml) contains a multistep run of [interpreter.ml](interpreter.ml) on a printer spooler with three clients; run it with `ocamlc -w -a -c interpreter.ml && ocaml interpreter.cmo interpreter_spooler.ml`

### Type checker
* [type_checker.v](type_checker.v) contains an algorithmic type checker inspired by [Giunti 2013](https://doi.org/10.1016/J.JLAP.2013.05.003), which passes to each subprocess the capabilities left unused by the previous ones instead of guessing environment splits, its soundness for `typeCheck` (Theorem algTypeCheck_sound), and the code for its extraction in OCaml
* [type_checker_complete.v](type_checker_complete.v) contains the completeness of the type checker (Theorem algTypeCheck_complete) and the equivalence with the type system (Corollary algTypeCheck_correct)
* [type_checker.ml](type_checker.ml) contains the extraction in OCaml
* [type_checker.ml.types](type_checker.ml.types) contains the types and values of [type_checker.ml](type_checker.ml)
* [typecheck_examples.ml](typecheck_examples.ml) contains tests of [type_checker.ml](type_checker.ml), on the printer spooler and on linear communication; run them with `ocamlc -w -a -c type_checker.ml && ocaml type_checker.cmo typecheck_examples.ml`
* [typecheck_spooler.v](typecheck_spooler.v) proves that the printer spooler is well typed (Theorem spooler_typed) by running the type checker in Rocq

### Libraries and auxiliary files
* [compat.v](compat.v) contains the compatibility layer for Rocq 9.2
* [CpdtTactics.v](CpdtTactics.v) contains tactics written by Adam Chlipala
* [LibTactics.v](LibTactics.v) contains tactics written by Arthur Chargueraud
<!-- * The remaining `*.v` files contain the preliminary results needed by the Subject reduction theorem (Theorem sr_left) -->
* [PORTING_ROCQ_9.2.md](PORTING_ROCQ_9.2.md) describes the port from Coq 8.8.2 to Rocq 9.2
* [report/tech-report.pdf](report/tech-report.pdf) contains the technical report with the results that appeared in [FORTE 2026](https://doi.org/10.1007/978-3-032-28187-6_7)
