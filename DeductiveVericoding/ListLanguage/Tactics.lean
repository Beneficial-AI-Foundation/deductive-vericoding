import DeductiveVericoding.ListLanguage.Basic
import Lean
import Mathlib.Tactic

/- # TACTICS : Here we have a collection of vericoding tactics-/

open ListLanguage

--goal closing tactics

def NilTactic {t : Tpe} {Pre : t.denote → Prop} {Post : t.denote → List Nat → Prop}
  (h : ∀ inp : t.denote, Pre inp → Post inp []) :
    Impl t .list Pre Post :=
  {code := .lam fun _ => .nil, correct := h}

def UnitTactic {t : Tpe} {Pre : t.denote → Prop} {Post : t.denote → Unit → Prop}
  (h : ∀ inp : t.denote, Pre inp → Post inp ()) :
    Impl t .unit Pre Post :=
  {code := .lam fun _ => .unit, correct := h}

def TrueTactic {t : Tpe} {Pre : t.denote → Prop} {Post : t.denote → Bool → Prop}
  (h : ∀ inp : t.denote, Pre inp → Post inp true) :
    Impl t .bool Pre Post :=
  {code := .lam fun _ => .true, correct := h}

def FalseTactic {t : Tpe} {Pre : t.denote → Prop} {Post : t.denote → Bool → Prop}
  (h : ∀ inp : t.denote, Pre inp → Post inp false) :
    Impl t .bool Pre Post :=
  {code := .lam fun _ => .false, correct := h}

def NumTactic {t : Tpe} {Pre : t.denote → Prop} {Post : t.denote → Nat → Prop} (n : Nat)
  (h : ∀ inp : t.denote, Pre inp → Post inp n) :
    Impl t .nat Pre Post :=
  { code := .lam fun _ => .num n, correct := h}

def IdentityTactic {t : Tpe} {Pre : t.denote → Prop} {Post : t.denote → t.denote → Prop}
  (h : ∀ inp : t.denote, Pre inp → Post inp inp) :
    Impl t t Pre Post :=
  { code := .lam fun k => .var k, correct := h}

def ContradictionTactic {s t : Tpe} {Pre : t.denote → Prop} {Post : t.denote → s.denote → Prop}
  (h : ∀ inp, Pre inp → False) :
    Impl t s Pre Post :=
  { code := .lam fun _ => default
    correct inp pre := False.elim <| h inp pre
  }

/- Tactics manipulating lists and pairs-/

/- reduces a list problem to a pair problem -/
def ConsTactic {t : Tpe} {Pre : t.denote → Prop} {Post : t.denote → List Nat → Prop}
  (impl : Impl t (.nat ⊗ .list) Pre (fun inp ⟨x, xs⟩ => Post inp (x :: xs))) :
    Impl t .list Pre Post :=
  { code := .lam fun k => .elimPair .cons (impl.code.appVar k)
    correct inp pre := by
      simpa [Trm.eval, Trm'.eval] using impl.correct inp pre
  }

/- reduces a boolean comparison to a pair problem -/
def LETactic {t : Tpe} {Pre : t.denote → Prop} {Post : t.denote → Bool → Prop}
  (impl : Impl t (.nat ⊗ .nat) Pre (fun inp ⟨x, y⟩ => Post inp (Nat.ble x y))) :
    Impl t .bool Pre Post :=
  { code := .lam fun k => .elimPair .le (impl.code.appVar k)
    correct inp pre := by
      simpa [Trm.eval, Trm'.eval] using impl.correct inp pre
  }

/- reduces a pair problem to two independent impls-/
def PairTactic {s t u : Tpe} {Pre : s.denote → Prop}
  (Post1 :  s.denote → t.denote → Prop) (Post2 :  s.denote → u.denote → Prop)
  (impl1 : Impl s t Pre Post1)
  (impl2 : Impl s u Pre Post2) :
    Impl s (t ⊗ u) Pre (fun inp out => Post1 inp out.1 ∧ Post2 inp out.2) :=
  { code := .lam fun k => .mkPair (impl1.code.appVar k) (impl2.code.appVar k)
    correct inp pre := by
      simpa [Trm.eval, Trm'.eval] using ⟨impl1.correct inp pre, impl2.correct inp pre⟩
  }

def FstTactic {s t u : Tpe} {Pre : s.denote → Prop} {Post : s.denote → t.denote → Prop}
  (impl : Impl s (t ⊗ u) Pre (fun inp out => Post inp out.1)) :
    Impl s t Pre Post :=
  { code := .lam fun k => (impl.code.appVar k).fst'
    correct inp pre := by simpa [Trm.eval, Trm'.eval] using impl.correct inp pre }

/- TODO: write Fst' and Snd' with stronger reduction-/

def SndTactic {s t u : Tpe} {Pre : s.denote → Prop} {Post : s.denote → u.denote → Prop}
  (impl : Impl s (t ⊗ u) Pre (fun inp out => Post inp out.2)) :
    Impl s u Pre Post :=
  { code := .lam fun k => (impl.code.appVar k).snd'
    correct inp pre := by simpa [Trm.eval, Trm'.eval] using impl.correct inp pre }

--should be scrapped at some point
def SwapTactic {s t u : Tpe} {Pre : s.denote × t.denote → Prop} {Post : s.denote × t.denote → u.denote → Prop}
  (impl : Impl (t ⊗ s) u (fun ⟨x, y⟩ => Pre ⟨y, x⟩) (fun ⟨x, y⟩ out => Post ⟨y, x⟩ out)) :
    Impl (s ⊗ t) u Pre Post :=
  { code := .lam fun k => .app impl.code (.mkPair (.snd (.var k)) (.fst (.var k))),
    correct inp pre := impl.correct ⟨inp.2, inp.1⟩ pre }

--should be scrapped

def AssocTactic {s t u v : Tpe} {Pre : v.denote × s.denote × t.denote → Prop} {Post : v.denote × s.denote × t.denote → u.denote → Prop}
  (impl : Impl ((v ⊗ s) ⊗ t) u (fun ⟨⟨x, y⟩, z⟩ => Pre ⟨x, y, z⟩) (fun ⟨⟨x, y⟩, z⟩ out => Post ⟨x, y, z⟩ out)) :
    Impl (v ⊗ s ⊗ t) u Pre Post :=
  { code := .lam fun k => .app impl.code <| .mkPair (.mkPair  (.fst (.var k)) (.fst (.snd (.var k)))) (.snd (.snd (.var k))),
    correct inp pre := impl.correct ⟨⟨inp.1, inp.2.1⟩, inp.2.2⟩ pre }

/- a tactic for eliminating Unit tpe from the input-/
def ElimUnitTactic {t s: Tpe} {Pre : Unit × t.denote → Prop} {Post : Unit × t.denote → s.denote → Prop}
  (impl : Impl t s (fun inp => Pre ((), inp)) (fun inp out => Post ((), inp) out)) :
    Impl (.unit ⊗ t) s Pre Post :=
  { code := .lam fun k => .app impl.code (.snd (.var k)), correct inp pre := impl.correct inp.2 pre }

/-Recursion Tactics-/

def ListRecTactic {s t u : Tpe} {d : Nat} (R : Recursor s u d)
    {Pre : s.denote → Prop} {Post : s.denote → t.denote → Prop}
    (h : ∀ x, Pre x → 0 < R.depth x → dup.Forall Pre (R.split x).2)
    (base : Impl s t (fun inp ↦ R.depth inp = 0 ∧ Pre inp) Post)
    (step : Impl (u ⊗ dup s d ⊗ dup t d) t
      (fun (p, (inp, res)) ↦ dup.Forall₂ Post inp res ∧ Pre (R.unsplit (p, inp)))
      (fun (p, inp, _) out ↦ Post (R.unsplit (p, inp)) out)) :
    Impl s t Pre Post :=
  { code := .listRec R base.code step.code
    correct := by
      intro inp
      -- `Trm.eval` of a `.listRec` is definitionally the recursor's fold.
      show Pre inp → Post inp (R.fold base.code.eval step.code.eval inp)
      induction inp using Recursor.fold.induct R with
      | case1 x hx =>
        intro pre
        rw [R.fold_eq, if_pos hx]
        exact base.correct x ⟨hx, pre⟩
      | case2 x hx ih =>
        intro pre
        have hpos : 0 < R.depth x := Nat.pos_of_ne_zero hx
        have hPre := (dup.forall_iff _).mp (h x pre hpos)
        rw [R.fold_eq, if_neg hx]
        nth_rw 1 [← R.unsplit_split x hpos]
        -- Each child is smaller, so the induction hypothesis gives it its `Post`;
        -- `dup.forall₂_map` lifts that pointwise over the whole tuple of children.
        refine step.correct ((R.split x).1, (R.split x).2, _)
          ⟨dup.forall₂_map _ fun y hy => ih y (R.depth_lt_of_mem hpos hy) (hPre y hy),
           ?_⟩
        rwa [R.unsplit_split x hpos]
  }

def ListRecTactic' {s t u : Tpe} {d : Nat} (R : Recursor s u d) {Pre : s.denote → Prop} {Post : s.denote → t.denote → Prop}
  (base : Impl s t (fun inp ↦ R.depth inp = 0 ∧ Pre inp) Post)
  (step : Impl (u ⊗ dup s d) t (fun inp ↦ Pre (R.unsplit inp)) (fun inp out ↦ Post (R.unsplit inp) out)) :
    Impl s t Pre Post :=
  { code := .listRec R base.code (.lam fun k => .app step.code <| .mkPair (.fst (.var k)) (.fst (.snd (.var k))))
    correct inp pre := by
      simp [Trm.eval, Trm'.eval, Recursor.fold]
      by_cases h : R.depth inp = 0 <;> simp [h]
      · exact base.correct inp ⟨h, pre⟩
      nth_rw 1 [← R.unsplit_split inp (Nat.zero_lt_of_ne_zero h)]
      apply step.correct
      rwa [R.unsplit_split inp (Nat.zero_lt_of_ne_zero h)]
  }

/- Finally we need tactics for relaxing the Pre and Post Conditions-/
def RelaxPreTactic {I O : Tpe} {Pre : I.denote → Prop} {Post : I.denote → O.denote → Prop} (Pre' : I.denote → Prop)
    (h : ∀ inp, Pre inp → Pre' inp)
    (impl : Impl I O Pre' Post) :
    Impl I O Pre Post :=
  { code := impl.code
    correct := fun inp hpre => impl.correct inp (h inp hpre) }

/-- Relax the postcondition to a globally-stronger one `Post'` (which may exploit the
    precondition `Pre`). The implementation is reused verbatim; only the specification is
    weakened. -/
def RelaxPostTactic {I O : Tpe} {Pre : I.denote → Prop} (Post Post' : I.denote → O.denote → Prop)
    (impl : Impl I O Pre Post')
    (h : ∀ inp, Pre inp → ∀ out, Post' inp out → Post inp out) :
    Impl I O Pre Post :=
  { code := impl.code
    correct := fun inp hpre => h inp hpre _ (impl.correct inp hpre) }

/- The following are tactics that make some kind of choice, their application is less straightforward -/

/- Split the goal into two cases, similar to by_cases in Lean -/
def CasesTactic {s t : Tpe} {Pre : s.denote → Prop} {Post : s.denote → t.denote → Prop} (cond : s.denote → Bool)
  (implCond : Impl s .bool Pre (fun inp out => out = cond inp))
  (implThen : Impl s t (fun inp => Pre inp ∧ cond inp) Post)
  (implElse : Impl s t (fun inp => Pre inp ∧ ¬ cond inp) Post) :
    Impl s t Pre (fun inp out => Post inp out) :=
  {
    code := .lam fun k => .ite (implCond.code.appVar k) (implThen.code.appVar k) (implElse.code.appVar k)
    correct inp pre := by
      have hc : implCond.code.eval inp = cond inp := implCond.correct inp pre
      by_cases hcond : cond inp
      · simp [Trm.eval, Trm'.eval, hc, hcond]
        exact implThen.correct inp ⟨pre, hcond⟩
      simp [Trm.eval, Trm'.eval, hc, hcond]
      exact implElse.correct inp ⟨pre, hcond⟩
  }

/- This Tactic picks a specific implementation that satisfies the Post Condition and leaves a proof obligation-/
def UseTactic {s t : Tpe} {Pre : s.denote → Prop} {Post : s.denote → t.denote → Prop}
  (target : s.denote → t.denote)
  (impl : Impl s t Pre (fun inp out => out = target inp))
  (h : ∀ inp, Pre inp → Post inp (target inp)) :
    Impl s t Pre Post :=
  { code := impl.code
    correct inp pre := by
      have : impl.code.eval inp = target inp := impl.correct inp pre
      simp [Trm.eval, this, h inp pre]
  }

/- here the human written tactics end-/

/- Build `Impl s u` by chaining `Impl s t` and `Impl t u`, maybe this can be scrapped  -/
def SplitTactic (s t u : Tpe) {Pre : s.denote → Prop} (target : s.denote → t.denote) (Post : t.denote → u.denote → Prop)
  (base : Impl s t Pre (fun inp out => out = target inp))
  (step : Impl t u (fun inp => ∃ s, Pre s ∧ inp = target s) Post) :
    Impl s u Pre (fun inp out => Post (target inp) out) :=
  { code := .lam fun k => .app step.code (.app base.code (.var k))
    correct inp pre := by
      have : base.code.eval inp = target inp := base.correct inp pre
      simp [Trm.eval, Trm'.eval, this]
      exact step.correct (target inp) ⟨inp, pre, rfl⟩
  }

/-  Version of SplitTactic without the precondition on the step case. -/
def SplitTactic' (s t u : Tpe) {Pre : s.denote → Prop} (target : s.denote → t.denote) (Post : t.denote → u.denote → Prop)
  (base : Impl s t Pre (fun inp out => out = target inp))
  (step : Impl t u (fun _ => True) Post) :
    Impl s u Pre (fun inp out => Post (target inp) out) :=
  { code := .lam fun k => .app step.code (.app base.code (.var k))
    correct inp pre := by
      have : base.code.eval inp = target inp := base.correct inp pre
      simp [Trm.eval, Trm'.eval, this]
      exact step.correct (target inp) trivial
  }

/- # METATACTICS : Here we have a collection of meta tactics, in order to make applications easier-/

open Lean Elab Tactic Meta

/-- `Tpe.denote t`, as an `Expr`. -/
def denoteExpr (t : Expr) : Expr := mkApp (mkConst ``Tpe.denote) t

/-- One reduction step for a projection out of an explicit pair: `(a, b).1 ↦ a` and
    `(a, b).2 ↦ b`, in both the `Prod.fst`/`Prod.snd` and the raw `Expr.proj` spelling.
    `none` if `e` is not such a redex. -/
def pairProjStep? (e : Expr) : Option Expr :=
  match e with
  | .proj ``Prod i inner =>
      if inner.isAppOfArity ``Prod.mk 4 then inner.getAppArgs[2 + i]? else none
  | _ =>
      if e.isAppOfArity ``Prod.fst 3 && e.appArg!.isAppOfArity ``Prod.mk 4 then
        e.appArg!.getAppArgs[2]?
      else if e.isAppOfArity ``Prod.snd 3 && e.appArg!.isAppOfArity ``Prod.mk 4 then
        e.appArg!.getAppArgs[3]?
      else none

/-- Iterate `pairProjStep?` at the head of `e`. -/
partial def whnfPairProj (e : Expr) : Expr :=
  match pairProjStep? e with
  | some e' => whnfPairProj e'
  | none => e

/-- Reduce every `(a, b).1`/`(a, b).2` redex occurring anywhere in `e`. Needed because a
    postcondition on a pair is usually stated via projections (`fun inp out => out.1 = … ∧
    out.2 = …`), and we inspect it at an explicit pair `(o₁, o₂)` of fresh components. -/
def reducePairProjs (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => return .done (whnfPairProj e))

/-- Take the body of a pair postcondition, already instantiated at two fresh components
    `o₁ o₂` (i.e. `Post inp (o₁, o₂)`), and split it into the bodies of `Post1` and `Post2`.

    The body must reduce to a conjunction `A ∧ B` in which `A` only constrains `o₁` and `B`
    only constrains `o₂` — precisely the shape `PairTactic` concludes with, so the split is
    correct *by definitional unfolding* and needs no extra proof. -/
def splitPairPost (o1 o2 body : Expr) : MetaM (Expr × Expr) := do
  let body ← reducePairProjs (← whnf body)
  unless body.isAppOfArity ``And 2 do
    throwError "Vpair: cannot split the postcondition into one condition per component: it is \
      not a conjunction `A ∧ B`:{indentExpr body}"
  let A := body.appFn!.appArg!
  let B := body.appArg!
  if A.containsFVar o2.fvarId! then
    throwError "Vpair: cannot split the postcondition: its first conjunct also constrains the \
      second component `o₂`:{indentExpr A}"
  if B.containsFVar o1.fvarId! then
    throwError "Vpair: cannot split the postcondition: its second conjunct also constrains the \
      first component `o₁`:{indentExpr B}"
  return (A, B)

/-- The work of `Vpair`: read the component types off the goal's output type, recover the two
    postconditions from the goal's postcondition, and apply `PairTactic`. -/
def vpairCore : TacticM Unit := do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← whnf (← goal.getType))
  unless tgt.isAppOf ``Impl do
    throwError "Vpair: goal is not `Impl s O Pre Post`:{indentExpr tgt}"
  let #[s, O, Pre, Post] := tgt.getAppArgs
    | throwError "Vpair: malformed `Impl` goal:{indentExpr tgt}"
  let Ow ← whnf O
  unless Ow.isAppOfArity ``Tpe.pair 2 do
    throwError "Vpair: the output type of the goal is not a pair:{indentExpr Ow}"
  let #[t, u] := Ow.getAppArgs
    | throwError "Vpair: malformed pair type:{indentExpr Ow}"
  -- Recover `Post1` and `Post2` by inspecting `Post` at an explicit pair of fresh components.
  let (post1, post2) ←
    withLocalDeclD `inp (denoteExpr s) fun inp =>
    withLocalDeclD `o₁ (denoteExpr t) fun o1 =>
    withLocalDeclD `o₂ (denoteExpr u) fun o2 => do
      let out ← mkAppM ``Prod.mk #[o1, o2]
      let (A, B) ← splitPairPost o1 o2 (mkAppN Post #[inp, out])
      return (← mkLambdaFVars #[inp, o1] A, ← mkLambdaFVars #[inp, o2] B)
  let gs ← goal.apply (mkAppN (mkConst ``PairTactic) #[s, t, u, Pre, post1, post2])
  replaceMainGoal gs

/-- **`Vpair` : `PairTactic` with the types and the two postconditions inferred.**

On a goal
```
Impl s (t ⊗ u) Pre (fun inp out => A[out.1] ∧ B[out.2])
```
`Vpair` reads the component types `t` and `u` off the goal's output type and recovers
`Post1 := fun inp o₁ => A[o₁]` and `Post2 := fun inp o₂ => B[o₂]` from the goal's
postcondition, then applies `PairTactic`. So instead of
```
refine PairTactic (s := …) (t := …) (u := …) (fun inp out => …) (fun inp out => …) ?_ ?_
```
one just writes `Vpair`, which leaves the two independent subgoals `Impl s t Pre Post1` and
`Impl s u Pre Post2`.

The postcondition is inspected at an explicit pair `(o₁, o₂)` of fresh components, so a
postcondition written as a match on the output (`fun inp ⟨x, xs⟩ => …`, as produced by
`ConsTactic`) and one written with projections (`fun inp out => out.1 = … ∧ out.2 = …`, as
produced by `simp`) are both recognised.

A postcondition that is still an *equation* between the built output and a target — `out = (a, b)`
or `out.1 :: out.2 = l` — is not literally a conjunction, and componentwise equality is only
propositionally (not definitionally) the same as equality of the constructed values. `Vpair`
therefore first tries the split as is, and on failure splits the equation with
`simp only [Tpe.denote, Prod.ext_iff, Prod.mk.injEq, List.cons.injEq]` and retries.
It fails, reporting the shape it could not handle, when the two components cannot be
separated — e.g. when a conjunct constrains both of them. -/
elab "Vpair" : tactic => do
  let st ← saveState
  try
    vpairCore
  catch e =>
    st.restore
    -- The postcondition is an equation between the built pair and a target: split it first.
    try
      evalTactic (← `(tactic|
        simp only [Tpe.denote, Prod.ext_iff, Prod.mk.injEq, List.cons.injEq]))
    catch _ =>
      st.restore
      throw e
    try
      vpairCore
    catch _ =>
      st.restore
      throw e
