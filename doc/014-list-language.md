# From specification to program, one proved step at a time

*Deductive vericoding in a small list language*

## The idea

Language models now write code faster than anyone can review it. *Vericoding*
([Bursuc et al., 2025](https://arxiv.org/abs/2509.22908)) asks them for more: code together with
a machine-checked proof that it meets a formal specification. If the proof checks, nobody has to
trust the code, or whoever wrote it.

The usual recipe is *generate, then verify*: propose a program, try to prove it correct, and retry
until a proof goes through. The hard part comes last. Proving a finished program correct is often
harder than writing it, and a failed proof rarely says whether the program or the proof is wrong.

The other way is to *derive* the program from the specification: break the specification into
smaller ones, solve those, and combine the solutions. Each step is a small rule, proved correct
once and for all, so the program and its proof are built together, and what is left to prove at
each step is a small, local fact. We call this **deductive vericoding**. A search for a derivation
can fail to find one, but it can never return a wrong program.

The idea is not new: deductive program synthesis goes back to
[Manna and Waldinger (1980)](https://doi.org/10.1145/357084.357090). A related line of work at the
Kestrel Institute refines specifications into code by correctness-preserving transformations:
KIDS ([Smith, 1990](https://doi.org/10.1109/32.58788)) and its successor Specware
([Srinivas and Jüllig, 1995](https://doi.org/10.1007/3-540-60117-1_22)), which treats
specifications and refinements as a category, an idea we take up in
[`DoubleCodable.lean`](../DeductiveVericoding/CategoryTheory/DoubleCodable.lean). Kestrel's APT
toolkit now does the same inside the ACL2 theorem prover, where each transformation step comes
with a proof that the new program is equivalent to the old one
([Coglio, Kaufmann and Smith, 2017](https://doi.org/10.4204/EPTCS.249.5)). In an earlier Coq
formalization ([Lim, 2022, Appendix A](jin-xing-lim-thesis.pdf)), choosing different
divide-and-conquer induction principles for one sorting specification yields insertion sort,
merge sort and quicksort. What has changed is the tooling: in Lean 4 the language, the prover and
the search live in one system, with automation strong enough to find many derivations by itself.

In this project we exhibit a vericoding system, which is rich enough to solve the sorting problem. Formally sorting can be specified by what a sorted output *is*:

```lean
def Sorted (inp out : List Nat) : Prop := Ordered out ∧ (List.Perm inp out)
```

`out` must be in order (each element at most the next) and a rearrangement of `inp`. Nothing says
how to sort. We will break this specification into smaller ones, settle each with a small fact
about `Ordered` or `Perm`, and get an insertion sort that is correct by construction.

To get there, we work in a deliberately small setting: a typed functional language over natural
numbers and lists of natural numbers. It is small enough that every rule can be proved, and rich
enough to need recursion and case splitting.

## The language

That setting is a **domain-specific language (DSL)**: a small programming language that we define
inside Lean just for this demo. The code is in
[`DeductiveVericoding/ListLanguage/`](../DeductiveVericoding/ListLanguage/), and the language
itself in [`Basic.lean`](../DeductiveVericoding/ListLanguage/Basic.lean). Why not write plain Lean
functions? Because we want to control what a program may contain. A DSL program is a syntax tree
built only from the constructs listed below, so the search can only produce programs made of them,
and we can print, inspect and translate what it produces. Keeping the language small also keeps
the rules few enough to prove every one.

The DSL's types are `unit`, `bool`, `nat`, `list` (lists of natural numbers only), pairs `s ⊗ t`
and functions `s ⇒ t`. Its terms are numbers, `true`/`false`, the comparison `le`,
`if … then … else`, pairs and their projections, lambda and application, the list constructors
`nil` and `cons` together with `head` and `tail`, and a single recursion construct, `listRec`
(see [Recursion](#recursion)). That is all. There is no general recursion, so every program
terminates, and there is no arithmetic, so numbers can be compared but never added.
[Limitations](#limitations) shows what these restrictions rule out.

Types are data too (an inductive type `Tpe`), and `Tpe.denote` maps each one to the Lean type its
values live in. The DSL's own symbols `⊗` and `⇒` keep its types apart from Lean's `×` and `→`,
which are what they denote:

```lean
abbrev Tpe.denote : Tpe → Type
  | .unit => Unit
  | .bool => Bool
  | .nat => Nat
  | .list => List Nat
  | t ⊗ u => t.denote × u.denote
  | t ⇒ u => t.denote → u.denote
```

So a DSL program of type `t` evaluates to a Lean value of type `t.denote`: a program of type
`list ⇒ list` evaluates to an actual Lean function `List Nat → List Nat`. This is what lets
specifications be ordinary Lean, written with ordinary functions and lemmas (`List.reverse`,
`List.Perm`, `≤`, …).

## Problems and combinators

Most code comes with a contract, even if it lives only in the documentation: what the code may
assume about its input, and what it promises about its output. Here the contract *is* the problem.
A **problem** is a Lean type `Impl inTpe outTpe Pre Post` (`Impl` for implementation) with four
parameters:

- `inTpe` and `outTpe`: the input and output types of the program we want;
- `Pre`, the **precondition**: what we may assume about the input;
- `Post`, the **postcondition**: what the output must satisfy, given the input.

A **solution** is a value of that type. It has two fields: `code`, a program from `inTpe` to
`outTpe`, and `correct`, a proof that on every input satisfying `Pre`, running `code` gives an
output satisfying `Post`:

```lean
structure Impl (inTpe outTpe : Tpe) (Pre : inTpe.denote → Prop)
    (Post : inTpe.denote → outTpe.denote → Prop) where
  code : Trm (inTpe ⇒ outTpe)
  correct : ∀ inp, Pre inp → Post inp (code.eval inp)
```

`Pre` and `Post` are ordinary Lean, so a specification can use any Lean function or lemma, while
`code` is a program in our small language, which Lean runs with `code.eval`.

Because the proof is part of the value, Lean accepts a solution only if its proof checks. So
stating a problem means writing down such a type, and solving it means producing a program that is
verified against it. Sorting, for example, is this problem
([`InsertionSort.lean`](../DeductiveVericoding/ListLanguage/InsertionSort.lean)):

```lean
abbrev SortingProblem := Impl .list .list (fun _ => True) (fun inp out => Sorted inp out)
```

Any list is a valid input (`Pre` is `True`), and the output must be sorted: in order, and a
rearrangement of the input. Other problems do assume something. Inserting a number into a list, as
insertion sort does, may assume that the list is already in order, and the precondition says so.

The simplest kind of problem names its answer outright, e.g. "return the list `[1, 2, 3]`"
([`Problems.lean`](../DeductiveVericoding/ListLanguage/Problems.lean)):

```lean
abbrev List123Problem := Impl .unit .list (fun _ => True) (fun _ out => out = [1,2,3])
```

It takes no input (`unit`), assumes nothing (`True`), and asks for an output equal to `[1, 2, 3]`.

### Combinators

How do we find a solution without writing it out by hand? The way a programmer designs top-down,
an approach known as *stepwise refinement*: split the task into smaller tasks ("to build a list,
build its head and its tail") until each one is easy. Each such step is a **combinator**
([`Tactics.lean`](../DeductiveVericoding/ListLanguage/Tactics.lean)): a refinement rule with its
proof built in, which says how to solve a problem given solutions to simpler ones.

In Lean, the problem still to be solved is the **goal**. Using a combinator (Lean's `apply`)
replaces the goal with the combinator's arguments. Some combinators *close* the goal: they produce
the code directly and leave only an **obligation**, a logical fact about the specification with no
code in it. Others *reduce* the goal to smaller problems. A third kind *relaxes* the goal: it
changes the specification but not the code.

Why build programs this way?

- **Code and proof grow together.** Each combinator carries its own correctness proof, so every
  step adds a piece of the program and the matching piece of the proof, and the finished program
  needs no separate verification.
- **You always see what is left.** After each step, the open goals say exactly what remains to be
  built.
- **The steps can be searched for.** A derivation is a sequence of choices from a small set of
  rules, which a machine can explore (see the end of the example below).

In the code, combinators are named `…Tactic`, because they are used the way Lean's tactics are:
`apply NilTactic`. To read a definition, treat its signature as the rule: the arguments are what
you still have to provide, and the result type is the problem it solves. The `code :=` line is the
piece of program it adds, and can be skimmed. Three small examples:

`NilTactic` (closing) returns the empty list. Its only requirement is an obligation: the empty list
satisfies the postcondition.

```lean
def NilTactic {t : Tpe} {Pre : t.denote → Prop} {Post : t.denote → List Nat → Prop}
  (h : ∀ inp : t.denote, Pre inp → Post inp []) :
    Impl t .list Pre Post :=
  {code := .lam fun _ => .nil, correct := h}
```

`IdentityTactic` (closing) returns the input unchanged, provided the input itself satisfies the
postcondition.

```lean
def IdentityTactic {t : Tpe} {Pre : t.denote → Prop} {Post : t.denote → t.denote → Prop}
  (h : ∀ inp : t.denote, Pre inp → Post inp inp) :
    Impl t t Pre Post :=
  { code := .lam fun k => .var k, correct := h}
```

`ConsTactic` (reducing) does not finish anything. It turns "produce a list" into "produce a pair
(head, tail)", which is a new, smaller `Impl` goal, and builds `head :: tail` from its solution:

```lean
def ConsTactic {t : Tpe} {Pre : t.denote → Prop} {Post : t.denote → List Nat → Prop}
  (impl : Impl t (.nat ⊗ .list) Pre (fun inp ⟨x, xs⟩ => Post inp (x :: xs))) :
    Impl t .list Pre Post :=
  { code := .lam fun k => .cons (.fst (.app impl.code (.var k))) (.snd (.app impl.code (.var k)))
    correct := impl.correct
  }
```

The others follow the same pattern. The ones used below are:
- `NumTactic n` (closing), which returns the constant `n`;
- `PairTactic` (reducing), which splits a pair-valued goal into one goal per component. We apply it
  with `Vpair`, a Lean tactic that works out `PairTactic`'s arguments from the goal;
- `FstTactic`/`SndTactic` (reducing), which produce a value by producing a pair and keeping its
  first or second component. Followed by `IdentityTactic`, they take a component of the input;
- `CasesTactic` (reducing), which produces an `if`;
- `RelaxPostTactic`/`RelaxPreTactic` (relaxing), which change the specification instead of the
  code.

### Example: three ways to solve `List123Problem`

**By hand.** A solution can be written directly, as a program together with its proof. Here the
proof is just `rfl`, because the program evaluates to `[1, 2, 3]` by computation
([`Solutions.lean`](../DeductiveVericoding/ListLanguage/Solutions.lean)):

```lean
def List123Solution : List123Problem := {
  code := .lam fun _ => .cons (.num 1) (.cons (.num 2) (.cons (.num 3) .nil))
  correct _ _ := rfl
}
```

**By applying combinators.** Instead of writing the program, we refine the goal. `apply ConsTactic`
asks for a head and a tail:

```
⊢ Impl unit (nat ⊗ list) (fun x => True) fun inp x =>
    match x with
    | (x, xs) => x :: xs = [1, 2, 3]
```

In words (`⊢` marks a goal): from no input, build a pair `(x, xs)` such that
`x :: xs = [1, 2, 3]`. `Vpair` splits that pair goal into one goal per component:

```
⊢ Impl unit nat  (fun x => True) fun inp o₁ => o₁ = 1
⊢ Impl unit list (fun x => True) fun inp o₂ => o₂ = [2, 3]
```

`NumTactic 1` closes the first, leaving only the logical obligation `∀ inp, True → 1 = 1`, which
`simp` proves. The second is the same kind of problem again, one element shorter, so the same steps
repeat until `NilTactic` closes `o₂ = []`:

```lean
def List123Solution' : List123Problem := by
  apply ConsTactic
  Vpair
  · apply NumTactic 1
    simp
  · apply ConsTactic
    Vpair
    · apply NumTactic 2
      simp
    · apply ConsTactic
      Vpair
      · apply NumTactic 3
        simp
      · apply NilTactic
        simp
```

The combinators assemble the program, and its correctness proof comes with it. Nobody wrote the
program text or its proof:

```
#eval List123Solution'.code.eval ()   -- [1, 2, 3]
```

Due to the nature of the stepwise derivation, the program is quite long and incomprehensible. In future work one could compress these generated programs while preserving correctness.

```
#eval ListLanguage.Trm.pretty List123Solution'.code -- "(λ x0 : Unit => (λ x1 : Unit => ((λ x2 : Unit => 1)(x1), (λ x3 : Unit => (λ x4 : Unit => ((λ x5 : Unit => 2)(x4), (λ x6 : Unit => (λ x7 : Unit => ((λ x8 : Unit => 3)(x7), (λ x9 : Unit => [])(x7)))(x6).1 :: (λ x10 : Unit => ((λ x11 : Unit => 3)(x10), (λ x12 : Unit => [])(x10)))(x6).2)(x4)))(x3).1 :: (λ x13 : Unit => ((λ x14 : Unit => 2)(x13), (λ x15 : Unit => (λ x16 : Unit => ((λ x17 : Unit => 3)(x16), (λ x18 : Unit => [])(x16)))(x15).1 :: (λ x19 : Unit => ((λ x20 : Unit => 3)(x19), (λ x21 : Unit => [])(x19)))(x15).2)(x13)))(x3).2)(x1)))(x0).1 :: (λ x22 : Unit => ((λ x23 : Unit => 1)(x22), (λ x24 : Unit => (λ x25 : Unit => ((λ x26 : Unit => 2)(x25), (λ x27 : Unit => (λ x28 : Unit => ((λ x29 : Unit => 3)(x28), (λ x30 : Unit => [])(x28)))(x27).1 :: (λ x31 : Unit => ((λ x32 : Unit => 3)(x31), (λ x33 : Unit => [])(x31)))(x27).2)(x25)))(x24).1 :: (λ x34 : Unit => ((λ x35 : Unit => 2)(x34), (λ x36 : Unit => (λ x37 : Unit => ((λ x38 : Unit => 3)(x37), (λ x39 : Unit => [])(x37)))(x36).1 :: (λ x40 : Unit => ((λ x41 : Unit => 3)(x40), (λ x42 : Unit => [])(x40)))(x36).2)(x34)))(x24).2)(x22)))(x0).2)"
```

**By search.** Every step above was "`apply` some combinator, then prove a small obligation".
`vericode`, described below, searches for such steps and finds this derivation on its own:

```lean
def List123Solution'' : List123Problem := by vericode
```

## Recursion

Most languages let a function call itself, and whether it terminates is a separate question: many
do not check, and Lean asks for a termination argument (`termination_by`) when it cannot find one
itself. Functional programmers often use a *fold* instead, a fixed recursion pattern such as
"combine the head with the result for the tail".

Our language has no general recursion. Its only loop is the fold `listRec R base step`, whose shape
is set by a parameter `R`, a **recursor**. This buys three things:

- **Every program terminates.**
- **Induction is proved once**, inside the recursion combinator `ListRecTactic` (below). A
  derivation gets the induction hypothesis for free instead of proving the recursion correct
  itself.
- **The shape is a choice.** Since the recursor is a parameter rather than built in, new shapes of
  recursion can be added the same way, and choosing one chooses the shape of the algorithm (more
  at the end of this section).

A recursor says how to take a value apart:
- whether it is a base case (its `depth` is `0`);
- otherwise, how to `split` it into some data plus smaller values of the same type, and how to put
  it back together (`unsplit`).

It also carries two proofs: that `unsplit` undoes `split`, and that the smaller values really are
smaller, so every `listRec` terminates. A recursor `Recursor s u d` splits a value of type `s` into
data of type `u` and `d` smaller values of type `s` (`dup s d` is the `d`-fold product of `s`):

```lean
structure Recursor (s u : Tpe) (d : Nat) where
  split : s.denote → u.denote × (dup s d).denote
  unsplit : u.denote × (dup s d).denote → s.denote
  depth : s.denote → Nat
  unsplit_split : ∀ x, depth x > 0 → unsplit (split x) = x
  descending : ∀ x, depth x > 0 → ((dup.toList (split x).2).map depth).foldl max 0 < depth x
```

`listRec` then runs like this:

```
                  listRec R base step x
                            │
            ┌─────── R.depth x = 0 ? ───────┐
            │                               │
           yes                             no
            ▼                               ▼
         base x                R.split x = (u, x₁, …, xₙ)
                                            │
                                            │  recurse on each smaller value:
                                            │    res₁ = listRec R base step x₁
                                            │      ⋮
                                            │    resₙ = listRec R base step xₙ
                                            ▼
                         step (u, (x₁, …, xₙ), (res₁, …, resₙ))
```

The recursor used most is `UnCons`
([`Recursors.lean`](../DeductiveVericoding/ListLanguage/Recursors.lean)): depth is the length of
the list, `split` takes `a :: l` to `(a, l)`, and there is one smaller value (`d = 1`):

```lean
def UnCons : Recursor .list .nat 1 := {
  split l := match l with
    | [] => ((0 : Nat), [])
    | x :: xs => (x, xs)
  unsplit y := y.1 :: y.2
  depth l := l.length
  unsplit_split l := by grind
  descending l := by grind
}
```

The `[]` case of `split` returns a dummy value that is never used: `[]` has depth `0`, so it is a
base case. With `UnCons`, `listRec` is ordinary head/tail recursion:

```
listRec UnCons base step [5, 6]
  = step (5, [6], listRec UnCons base step [6])
  = step (5, [6], step (6, [], listRec UnCons base step []))
  = step (5, [6], step (6, [], base []))
```

The combinator for recursion is **`ListRecTactic R`**. It produces `listRec R base step`, and its
correctness proof is an induction over the recursor's depth. It leaves three goals:

- a goal for `base`, the program for inputs of depth `0`;
- a goal for `step`, whose precondition says that the recursive results already satisfy the
  postcondition (the induction hypothesis);
- a side condition: if an input satisfies `Pre` and is not a base case, its smaller values satisfy
  `Pre` too. Otherwise the recursive results could not be trusted, since the postcondition is only
  promised for inputs that satisfy `Pre`.

### Example: appending to a list

We derive one program in two variants: first appending the constant `1` to a list, then appending a
value `a` taken from the input, which needs a recursor that carries `a` along.

Take the problem "append `1` to the end of a list"
([`Problems.lean`](../DeductiveVericoding/ListLanguage/Problems.lean)):

```lean
abbrev AppendConstantProblem :=
  Impl .list .list (fun _ => True) (fun inp out => out = inp.append [1])
```

The specification uses Lean's own `List.append`, but the language has no append: the derivation
has to build appending out of `listRec` and `cons`.

Here is its derivation (`AppendConstantSolution'` in
[`Solutions.lean`](../DeductiveVericoding/ListLanguage/Solutions.lean)), with the goal Lean shows
after each step.

**Recursion.** `apply ListRecTactic UnCons` leaves the three goals above. The side condition holds
trivially here, because `Pre` is `True` (the first `· simp` in the script below closes it). It
matters once `Pre` says something: when inserting into a list that must be in order, as insertion
sort does, it asks for a proof that the tail of an ordered list is ordered. The base goal and the
step goal are:

```
case base
⊢ Impl list list (fun inp => UnCons.depth inp = 0 ∧ True) fun inp out => out = List.append inp [1]

case step
⊢ Impl (nat ⊗ list ⊗ list) list (fun x => x.2.2 = x.2.1 ++ [1])
       fun x out => out = x.1 :: (x.2.1 ++ [1])
```

The step goal is shown after `simp`. Its input is the triple `(hd, tl, res)` from the diagram, and
its precondition is the *induction hypothesis*: `res = tl ++ [1]`. The step only receives the
pieces, so its postcondition is the original one applied to the input put back together by
`unsplit`: `(hd :: tl) ++ [1]`, which `simp` turns into `hd :: (tl ++ [1])`. This is why a recursor
needs `unsplit`.

**The step case.** `pushpre` is a Lean tactic, not a combinator: it adds no code. It uses that
equation to rewrite the postcondition, replacing `tl ++ [1]` by `res`:

```
⊢ Impl (nat ⊗ list ⊗ list) list (fun x => x.2.2 = x.2.1 ++ [1]) fun inp out => out = inp.1 :: inp.2.2
```

Now the goal says what to build: `hd :: res`. `ConsTactic` followed by `Vpair` splits it into one
goal per component:

```
⊢ Impl (nat ⊗ list ⊗ list) nat  … fun inp o₁ => o₁ = inp.1      -- the head: take hd
⊢ Impl (nat ⊗ list ⊗ list) list … fun inp o₂ => o₂ = inp.2.2    -- the tail: take res
```

Both are closed by projecting out of the input (`FstTactic`/`SndTactic`, then `IdentityTactic`).

**The base case.** Here the input is `[]`, and the goal is `out = [] ++ [1]`. After `ConsTactic`,
`pushpre` and `simp` it becomes a pair goal:

```
⊢ Impl list (nat ⊗ list) (fun inp => inp = []) fun inp out => out.1 = 1 ∧ out.2 = []
```

`Vpair` splits it, `NumTactic 1` closes `o₁ = 1`, and `NilTactic` closes `o₂ = []`.

The finished `Impl` contains the program `listRec(λ _ => [1], λ (hd, tl, res) => hd :: res)`
(simplified by hand; the printed term is longer, full of trivial `(λ x => …) y` steps that each
combinator adds), and its correctness proof was assembled along the way:

```
#eval AppendConstantSolution'.code.eval [5, 6]   -- [5, 6, 1]
```

The full tactic script:

```lean
def AppendConstantSolution' : AppendConstantProblem := by
  apply ListRecTactic UnCons
  · simp
  · apply ConsTactic
    simp [denote, UnCons.depth_eq_zero_iff, List.append_eq]
    pushpre
    simp
    Vpair
    · apply NumTactic 1
      simp
    · apply NilTactic
      simp
  · simp [Tpe.denote, dup, UnCons]
    pushpre
    apply ConsTactic
    Vpair
    · apply FstTactic
      apply IdentityTactic
      simp
    · apply SndTactic
      apply SndTactic
      apply IdentityTactic
      simp
```

That is a long script, but every step either applies a combinator or rewrites the goal (`simp`,
`pushpre`), so `vericode` (explained in the [next section](#vericode-searching-for-the-derivation))
finds a derivation of the same program on its own:

```lean
def AppendConstantSolution'' : AppendConstantProblem := by vericode
```

### Appending a value from the input: `Param`

Now take "append `a` to the end of `l`", where `a` is part of the input (`Problems.lean`):

```lean
abbrev AppendProblem := Impl (.nat ⊗ .list) .list (fun _ => True) (fun ⟨a, l⟩ out => out = l.append [a])
```

The recursion should still run over the list `l`, but the input is now a pair `(a, l)`, which
`UnCons` cannot split. Simply dropping `a` does not work either: the base case has to return
`[a]`, so every recursive call needs to know `a`. What is needed is a recursor that splits `l` as
`UnCons` does and hands the unchanged `a` along to each smaller value.

`Param` builds exactly that from any recursor. Given `R : Recursor s u d`, it gives a
`Recursor (t ⊗ s) u d` that splits the `s` part with `R` and pairs every smaller value with the same
parameter:

```
(Param UnCons).split (9, [5, 6]) = (5, (9, [6]))
```

The derivation is the AppendConstant one with this recursor:
`apply ListRecTactic (Param (t := .nat) Nat.one_pos UnCons)`. Here `(t := .nat)` is the type of the
parameter `a`, and `Nat.one_pos` proves `1 > 0`: `Param` needs the recursor to produce at least one
smaller value, because it takes `a` back from them when it puts the input together again. The base
case now returns `[a]` by taking `a` from the input instead of the constant `1`. `vericode` finds
this derivation too:

```lean
def AppendSolution'' : AppendProblem := by vericode
```

```
#eval AppendSolution''.code.eval (9, [5, 6])   -- [5, 6, 9]
```

Besides `UnCons` and `Param`, `Recursors.lean` defines `Halve`, which splits a list into *two*
halves. The recursor decides the shape of the program a derivation produces. With `UnCons`, the
step combines the head with the result for the tail, the shape of insertion sort. With `Halve`, it
combines the results for two halves, the divide-and-conquer shape of merge sort. So choosing the
recursor, a single `apply`, chooses the kind of algorithm; the rest of the derivation fills in the
base and the step. No derivation uses `Halve` yet (see [Limitations](#limitations)). `Halve`'s
depth is the length minus one, so both the empty list and one-element lists are base cases: halving
`[x]` would give `[]` and `[x]` again, which is not smaller.

## `vericode`: searching for the derivation

`vericode` searches for the derivation automatically
([`VericodeTactic.lean`](../DeductiveVericoding/ListLanguage/VericodeTactic.lean)). It is built on
aesop, Lean's general-purpose proof search, and builds programs only from the proved combinators,
so whatever it finds is correct by construction, just like a derivation by hand. The nine smoke
tests at the end of [`Solutions.lean`](../DeductiveVericoding/ListLanguage/Solutions.lean), four of
them recursive, are solved without guidance, for example:

```lean
def AppendSolution''  : AppendProblem  := by vericode  -- append a value to the end of a list
def ReverseSolution'' : ReverseProblem := by vericode  -- reverse a list
def ConcatSolution''  : ConcatProblem  := by vericode  -- concatenate two lists
```

Some combinators need an argument that a plain `apply` cannot work out from the goal, such as the
number `n` in `NumTactic n`. So most of the work went into small **front-ends** that compute such
arguments from the goal:

- `projClose` builds a whole chain of projections `inp.2.1` in one step.
- `numClose` reads the constant `n` off `out = n`.
- `Vpair` reads the two component goals off a pair-valued goal and applies `PairTactic`.
- `LEEqTactic` and `PairEqTactic` handle the shapes `out = Nat.ble a b` and `out = (a, b)`.
- `listRecUC` chooses the recursor from the input type (`UnCons` for `.list`, `Param … UnCons` for
  `_ ⊗ .list`). It then normalizes the base and step goals and applies `pushpre` once. It refuses
  to recurse when the postcondition does not mention the list, or when the precondition already
  says the list is empty.
- `appList` and `introTac` let the search *invent a helper function*: apply a function to a sub-list
  of the input, then derive that function separately.

The `Reverse` problem shows how these fit together. Its specification is
`Impl .list .list (fun _ => True) (fun l out => out = l.reverse)`. After one `listRecUC` the step
goal is `out = res ++ [hd]`, which no combinator builds directly. `appList` abstracts `res` and asks
for a helper `f` with `f x = x ++ [hd]`. `introTac` turns that into an ordinary problem with input
`(…, x)`, and a second `listRecUC` solves it: it is `AppendProblem` again, appending `hd`, a value
from the input, with `Param … UnCons`. The resulting program is a nested `listRec`, and it runs:

```
#eval ReverseSolution''.code.eval [1,2,3,4]   -- [4, 3, 2, 1]
```

It is the slow reverse, though: the inner loop runs again at every step, so it takes quadratic
time. The search finds *a* correct program, not the fastest one.

A search can also make choices that look right but fail later. The search rules are tuned with
that in mind:
- Leaf closers are *unsafe* rules. `NilTactic` applies to every list-valued goal, and if its
  obligation turns out false (`inp.1 :: inp.2 = []`), aesop has to be able to undo it.
- `pushpre` is not a free-standing rule. A step precondition `res = f l` can be used in either
  direction, and as a rule it flips the goal back and forth forever.

The printed programs are correct but long: every combinator wraps its sub-programs in a lambda,
which leaves many trivial `(λ x => …) y` steps. `#eval Trm.pretty …` shows them unsimplified; the
programs below are simplified by hand.

`vericode` can also be given facts about the specification, as `vericode [l₁, …]`; the
[next section](#relational-specifications) shows why that is needed.

## Relational specifications

So far, every specification in [`Problems.lean`](../DeductiveVericoding/ListLanguage/Problems.lean)
has named its answer: `out = l.reverse` already says *which* list to return, using a Lean function,
so a derivation only has to rebuild that function in our language. Most real specifications are
different. They describe what a correct output looks like, not which output it is. Sorting is the
standard example: the output must be in order and a rearrangement of the input, and nothing says
how to get there. Such *relational* specifications relate the input and the output without naming
the output, and they are where a derivation has to invent something the specification never
mentions, such as a test or a branch. Solving them takes two more abilities in `vericode`, which is
why they come after it.

Take filtering: keep the elements of `l` that are at most `a`
([`HarderProblems.lean`](../DeductiveVericoding/ListLanguage/HarderProblems.lean)):

```lean
def FilterSpec : Nat × List Nat → List Nat → Prop := fun (a, l) out =>
  out.Sublist l ∧ (∀ x ∈ out, x ≤ a) ∧ (∀ x ∈ l, x ≤ a → x ∈ out)
```

The specification says three things: `out` keeps elements of `l` in their order (`Sublist`), every
element of `out` is at most `a`, and every element of `l` that is at most `a` appears in `out`. It
never mentions the comparison `b ≤ a` that the program needs. The search gets two more
capabilities for this:

- **`relaxPost` with user lemmas.** `vericode [l₁, …]` takes facts *about the specification*.
  `relaxPost`, the search's front-end for `RelaxPostTactic`, uses each lemma in one of two ways:
  - as a rewrite, if the lemma is an equation or an "if and only if";
  - backwards, as an implication: its conclusion is matched against the postcondition, and
    whatever the precondition cannot supply becomes the new postcondition.

  For Filter, one of the lemmas says: if `res` is a correct answer for `l` and `b ≤ a`, then
  `b :: res` is a correct answer for `b :: l`:

  ```lean
  theorem FilterSpec_keep (a b : Nat) (l res out : List Nat) (hres : FilterSpec (a, l) res)
      (hb : b ≤ a) (h : out = b :: res) : FilterSpec (a, b :: l) out
  ```

  `relaxPost` uses it backwards and turns the step goal `FilterSpec (a, b :: l) out` into
  `out = b :: res`. It gets `res` from the precondition and `b ≤ a` from the branch condition.

- **`natCases` invents the case split.** The only decisions the language can make are comparisons
  of numbers. So at a goal whose output the postcondition does not determine, `natCases` offers one
  `CasesTactic` per comparison of two `.nat` values in the input, and the search picks one. The
  candidates are restricted to comparisons with the element currently being processed.

With these, the derivation is one line:

```lean
def FilterSolution : FilterProblem := by
  vericode [FilterSpec_nil, FilterSpec_keep, FilterSpec_drop]
```

It produces, after simplifying by hand, `listRec(λ _ => [], λ (b, ((a, l), res)) => if b ≤ a then
b :: res else res)`:

```
#eval FilterSolution.code.eval (3, [5,1,4,2,3,7])   -- [1, 2, 3]
```

The lemmas say nothing about *how* to compute the answer. They are true facts about the
specification, and the program falls out of the search. When a specification allows many outputs,
the search returns one of them: for "any rearrangement of `l`" (Perm below), it finds the identity.
All 13 problems in `HarderProblems.lean` are solved. Most take a single `vericode [lemmas]` call.
Two are *guided*: written by hand with combinators, with `vericode` closing the smaller goals.

| Problem | Output | How |
|---|---|---|
| Witness, Cmp, UB, Order | one of two numbers; a comparison; an upper bound of two numbers; the pair in order | `vericode [lemmas]` |
| Perm | any permutation (the identity is found) | `vericode [perm_of_eq]` |
| Append (relational) | `a :: l` reordered with `a` last | `vericode [lemmas]` |
| Filter, Partition | sub-list / pair of lists | `vericode [lemmas]` |
| MaxList, Min, AllLE | folds into `.nat` / `.bool` | `vericode [lemmas]` |
| MinMax | min and max in one pass | guided: the two comparisons are given |
| Merge (of sorted lists) | sorted merge, by inserting each element of the second list (quadratic, not the usual linear merge) | guided: reuses `InsertionSolution` (see [Limitations](#limitations)) |

Some sample runs:

```
#eval PartSolution.code.eval (3, [5,1,4,2,3,7])   -- ([1, 2, 3], [5, 4, 7])
#eval OrderSolution.code.eval (7, 2)              -- (2, 7)
#eval MinMaxSolution.code.eval (4, [7,1,9])       -- (1, 9)
```

Sorting is the relational specification this post has been heading for. Its derivation is guided
too, and the [next section](#sorting) walks through it.

## Sorting

Sorting is the main example of this post. Every programmer knows it, its specification fits in
one line, and yet it says nothing about how to sort, while many different algorithms meet it. That
makes it the natural test for deriving programs: the derivation has to supply the algorithm, and
the specification only checks the result.

The specification is relational
([`InsertionSort.lean`](../DeductiveVericoding/ListLanguage/InsertionSort.lean)): it says only what
a sorted output is, namely ordered (each element at most the next) and a permutation of the input.
Here it is in full, with `Ordered` spelled out:

```lean
def Ordered : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => x ≤ y ∧ Ordered (y :: xs)

def Sorted (inp out : List Nat) : Prop := Ordered out ∧ (List.Perm inp out)

abbrev SortingProblem := Impl .list .list (fun _ => True) (fun inp out => Sorted inp out)
```

The derivation below is *guided*: the case split, the outputs, and the reduction of sorting to
insertion are chosen by hand. `vericode` cannot find it on its own yet. Sorting needs a helper with
a precondition (insertion only works into an ordered list), and the search only invents helpers
without one. Insertion's own recursion has a side condition, that the tail of an ordered list is
ordered, which needs a case split on the list that no rule performs. And the facts about `Ordered`
and `Perm` it relies on need real proofs. We are working on closing these gaps, and the Conclusion
comes back to them as future work.

Insertion sort is derived in two layers:

1. **Insertion into an already sorted list.** This is a problem of its own, with a precondition:

   ```lean
   abbrev InsertProblem := Impl (.nat ⊗ .list) .list (fun inp => Ordered inp.2)
     (fun ⟨a, l⟩ out => Sorted (a :: l) out)
   ```

   `InsertionSolution` solves it with `ListRecTactic (Param UnCons)` (recurse over `l`, carrying
   `a`). Its side condition is the one above, proved by hand. Then `CasesTactic` compares `a` with
   the head of the list:
   - if `a` is at most the head, the answer is `a :: l`;
   - otherwise, it is the head followed by the recursive result.

   Each branch picks its output with `UseTactic`, which names the output as a Lean value, asks for a
   program that computes it, and leaves a proof obligation that this output satisfies `Sorted`.
   Those obligations are proved with lemmas about `Ordered` and `Perm`.

2. **Sorting.** `InsertionSortSolution` recurses over the input with `UnCons`. In the step, the
   recursive result `res` is a sorted permutation of the tail. So by `RelaxPostTactic` it is enough
   to produce *some* sorted version of `hd :: res`: an insertion problem. `SplitTactic` chains two
   programs, one computing `(hd, res)` from the step's input and one inserting `hd` into `res`, for
   which `InsertionSolution` is reused as is:

   ```lean
   def InsertionSortSolution : SortingProblem := by
     apply ListRecTactic UnCons
     · simp  -- side condition: trivial, since `Pre` is `True`
     · -- base case: the empty list sorts to `[]`
       refine UseTactic (fun inp => []) ?_ ?_
       · apply NilTactic
         simp
       · simp [Sorted, Ordered]
     simp [dup, UnCons]
     -- step: it is enough to sort `a :: res`, an insertion problem
     refine RelaxPostTactic _ (fun (a, l, res) out => Sorted (a :: res) out) ?_ ?_
     · refine RelaxPreTactic (fun (a, l, res) => Ordered res) (fun _ pre => pre.1) ?_
       -- compute `(a, res)`, then insert `a` into `res`
       refine SplitTactic (.nat ⊗ .list ⊗ .list) (.nat ⊗ .list) .list (fun (a, l, res) => (a, res)) (fun (a, res) out => Sorted (a :: res) out) ?_ ?_
       · Vpair
         · apply FstTactic
           apply IdentityTactic
           simp
         · apply SndTactic
           apply SndTactic
           apply IdentityTactic
           simp
       refine RelaxPreTactic (fun (a, res) => Ordered res) ?_ ?_
       · intro (a, res) ⟨s, hs1, hs2⟩
         have : res = s.2.2 := by grind
         exact this ▸ hs1
       exact InsertionSolution  -- reuse the insertion derivation as is
     · -- why that is enough: `res` is a permutation of the tail
       intro (a, l, res) pre out
       exact (SortedPerm_iff _ _ _ (List.Perm.cons _ pre.2.symm)).mp
   ```

```
#eval InsertionSolution.code.eval (4, [1, 3, 5, 7])           -- [1, 3, 4, 5, 7]
#eval InsertionSortSolution.code.eval [3, 1, 4, 1, 5, 9, 2, 6]  -- [1, 1, 2, 3, 4, 5, 6, 9]
```

With `Halve` instead of `UnCons`, the same specification would lead to merge sort; that derivation
was attempted but is not finished (see [Limitations](#limitations)). Two related results elsewhere
in the repository:
- `MergeSolution` in
  [`HarderProblems.lean`](../DeductiveVericoding/ListLanguage/HarderProblems.lean) reuses
  `InsertionSolution` the same way, to merge two sorted lists.
- In the parametrized language, `vericodeP [insertVal, sorted]`
  ([`InsertionSort_hacky.lean`](../DeductiveVericoding/ListLanguage/Parametrized/InsertionSort_hacky.lean))
  derives insertion sort with a single search, but from a specification that names its answer
  (`out = sorted l`, with `sorted` written in Lean as insertion sort), not from the relational
  `Sorted`.

## A parametrized variant

`ListLanguage/Parametrized/` is a second, de Bruijn-style language. Terms carry a typed parameter
context, and problems are `ImplP Γ t Cond`. It comes with its own search, `vericodeP`. With the
problem-specific definitions handed to it, `vericodeP [insertVal, sorted]` derives insertion sort
outright (`InsertionSort_hacky.lean`). `Translation.lean` translates solutions back into the list
language. Its `.listRec` becomes `listRec` with the `UnCons` recursor, and the translation is proved
to preserve meaning (`toList'_eval`), so `toImpl` turns a solved parametrized problem into a genuine
`ListLanguage.Impl`.

This is a proof of concept for an important idea. One can think of this translation as a functor taking specifications in one language to another, then taking programs in the second language and translating them back to the first language. This is important since the shape of a language informs the kinds of programs one may write in that language. The vericoding approach might find different algorithms depending on the structure of the language (for example insertion sort is much easier to derive than merge sort in this DSL). Therefore translating between languages is an important feature that lets us exploit various inherent structures of the specifications. 

## Limitations

- **Sorting is guided.** `vericode` cannot derive insertion sort from `Sorted` on its own yet (see
  [Sorting](#sorting)).
- **Recursion in `vericode`** only uses `UnCons` and `Param UnCons`: it recurses only when the
  input is a list or a pair `(x, list)`, and always on that list. `Halve` exists, but nothing
  derives with it yet; a merge-sort derivation was attempted and not finished.
- **The parametrized translation** always goes through `UnCons`.
- **Two of the harder problems are guided.** MinMax needs two nested case splits, which is more
  than the search can afford. Merge needs an insertion helper that the search cannot invent, and
  the side condition of its recursion needs a case split on the list that no rule performs.
- **Search cost.** `FilterSolution` needs 4× Lean's default heartbeat budget (Lean's limit on how
  much work a proof may take), and `HarderProblems.lean` takes about a minute to build.
- **Correct, not efficient.** Derivations aim at correctness, not speed: the derived reverse and
  merge take quadratic time.
- **Specification shape.** A postcondition headed by `∀` defeats the lemma matching (frontier
  item 2 in [`HarderProblems.lean`](../DeductiveVericoding/ListLanguage/HarderProblems.lean)).
- **Out of reach** (frontier items 3–6): equality tests (the search deliberately never splits twice
  on the same pair of numbers), testing a list for emptiness (`head` and `tail` have no
  combinator), folds that return functions (no combinator applies a function taken from the
  input), and arithmetic (the language has none).
- **The output is unsimplified.** There is no simplifier for the synthesized terms yet.

## Conclusion

We built a small typed list language inside Lean, together with a set of combinators. Each
combinator is a refinement rule proved correct once, so any program built from them is correct by
construction. Derivations can be done by hand or found by `vericode`. The search solves the
problems that name their answer, such as append, reverse and concatenation, and, given true facts
about the specification, most of the relational ones, such as filter and partition. Sorting, the main example,
is derived from the one-line relational specification `Sorted` as an insertion sort. The
derivation is guided, but every step in it is a proved combinator.

Some directions for future work include

- **Sorting without guidance.** This needs three things the search does not have yet: inventing
  helpers that come with a precondition, as insertion does; a case split on whether a list is empty,
  to discharge side conditions like "the tail of an ordered list is ordered"; and better automation
  for the facts about `Ordered` and `Perm`.
- **Other recursion schemes.** Finishing a merge-sort derivation with `Halve`, and letting the
  search choose the recursor, so that different choices can lead to different algorithms for the
  same specification.
- **A richer language.** Equality tests, emptiness tests and arithmetic would bring the remaining
  frontier problems within reach.
- **Better programs.** A simplifier for the synthesized terms, and some way to prefer efficient
  derivations over merely correct ones.
- **Translations between languages.** Extending the verified translation beyond `UnCons`, so a
  problem can be solved in whichever language makes its derivation easiest.

## Where to look

| File | Contents |
|---|---|
| [`README.md`](../README.md) | how to build the project (Lean `v4.24.0`, `lake build`) |
| [`ListLanguage/Basic.lean`](../DeductiveVericoding/ListLanguage/Basic.lean) | types, terms, `Recursor`, `Impl` |
| [`ListLanguage/Recursors.lean`](../DeductiveVericoding/ListLanguage/Recursors.lean) | `UnCons`, `Param`, `Halve` |
| [`ListLanguage/Tactics.lean`](../DeductiveVericoding/ListLanguage/Tactics.lean) | the combinators |
| [`ListLanguage/VericodeTactic.lean`](../DeductiveVericoding/ListLanguage/VericodeTactic.lean) | `vericode`, its front-ends, `relaxPost`, `natCases` |
| [`ListLanguage/VericodeRuleSet.lean`](../DeductiveVericoding/ListLanguage/VericodeRuleSet.lean) | declares `vericode`'s rule set, `VericodeL` |
| [`ListLanguage/Problems.lean`](../DeductiveVericoding/ListLanguage/Problems.lean), [`Solutions.lean`](../DeductiveVericoding/ListLanguage/Solutions.lean) | specs; solutions by hand, by combinators, by `vericode` |
| [`ListLanguage/InsertionSort.lean`](../DeductiveVericoding/ListLanguage/InsertionSort.lean) | sorting specs, guided insertion sort |
| [`ListLanguage/HarderProblems.lean`](../DeductiveVericoding/ListLanguage/HarderProblems.lean) | relational specs, their solutions, the frontier |
| [`ListLanguage/Parametrized/`](../DeductiveVericoding/ListLanguage/Parametrized/) | de Bruijn variant, `vericodeP`, verified translation |
