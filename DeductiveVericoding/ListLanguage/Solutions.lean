import DeductiveVericoding.ListLanguage.Problems
import DeductiveVericoding.ListLanguage.Tactics
import DeductiveVericoding.ListLanguage.Recursors
import DeductiveVericoding.ListLanguage.VericodeTactic

open ListLanguage Tpe

/-!
# Solutions

Implementations for the specifications in `Problems.lean`. Each `XXXSolution` is a hand-written
term together with its correctness proof; each `XXXSolution'` is the same problem derived by
`apply`ing the combinators from `Tactics.lean` instead.
-/

/-! # Hand-written solutions -/

def UnitSolution : UnitProblem := {
  code := .lam fun _ => .unit
  correct _ _ := rfl
}

def NilSolution : NilProblem := {
  code := .lam fun _ => .nil
  correct _ _ := rfl
}

def FstSolution : FstProblem := {
  code := .lam fun k => .fst (.var k)
  correct _ _ := rfl
}

def SndSolution : SndProblem := {
  code := .lam fun k => .snd (.var k)
  correct _ _ := rfl
}

def SwapSolution (s : Tpe) : SwapProblem s := {
  code := .lam fun k => .mkPair (.snd (.var k)) (.fst (.var k))
  correct _ _ := rfl
}

def ConsSolution : ConsProblem := {
  code := .lam fun k => .cons (.fst (.var k)) (.snd (.var k))
  correct _ _ := rfl
}

def NumToListSolution : NumToListProblem := {
  code := .lam fun k => .cons (.var k) .nil
  correct _ _ := rfl
}

def List123Solution : List123Problem := {
  code := .lam fun _ => .cons (.num 1) (.cons (.num 2) (.cons (.num 3) .nil))
  correct _ _ := rfl
}

def AppendConstantSolution : AppendConstantProblem := {
  code := .listRec UnCons (.lam fun _ => .cons (.num 1) .nil)
      (.lam fun p => .cons (.fst (.var p)) (.snd (.snd (.var p))))
  correct inp _ := by
    induction inp with
    | nil => simp [Trm.eval, Trm'.eval, Recursor.fold_eq, UnCons]
    | cons a l ih =>
      simp [Trm.eval, Trm'.eval] at ⊢ ih
      rw [Recursor.fold_eq]
      simpa [UnCons]
}

def AppendSolution : AppendProblem := {
  code := .listRec (Param (t:=.nat) Nat.one_pos UnCons) (.lam fun k => .cons (.fst (.var k)) .nil) (.lam fun p => .cons (.fst (.var p)) (.snd (.snd (.var p))))
  correct inp _ := by
    obtain ⟨p, inp⟩ := inp
    induction inp with
    | nil => simp [Trm.eval, Trm'.eval, Recursor.fold_eq, UnCons, Param]
    | cons a l ih =>
      simp [Trm.eval, Trm'.eval] at ⊢ ih
      rw [Recursor.fold_eq]
      simpa [UnCons, Param]
}

def ReverseSolution : ReverseProblem := {
  code := .listRec UnCons (.lam fun _ => .nil) (.lam fun k => .app AppendSolution.code (.mkPair (.fst (.var k)) (.snd (.snd (.var k)))))
  correct inp _ := by
    induction inp with
    | nil => simp [Trm.eval, Trm'.eval, Recursor.fold]
    | cons a l ih =>
      simp [Trm.eval, Trm'.eval, Trm.eval] at ih ⊢
      rw [Recursor.fold]
      simp [dup.map]
      have : (UnCons.split (a :: l)).2 = l := rfl
      rw [this, ih]
      exact AppendSolution.correct (a, l.reverse) trivial
  }

def ConcatSolution : ConcatProblem := {
  code := .listRec (Param (t:=.list) Nat.one_pos UnCons) (.lam fun k => .fst (.var k)) (.lam fun p => .cons (.fst (.var p)) (.snd (.snd (.var p))))
  correct inp _ := by
    obtain ⟨p, inp⟩ := inp
    induction inp with
    | nil => simp [Trm.eval, Trm'.eval, Recursor.fold_eq, UnCons, Param]
    | cons a l ih =>
      simp [Trm.eval, Trm'.eval] at ⊢ ih
      rw [Recursor.fold_eq]
      simpa [UnCons, Param]
}

def IsEmptySolution : IsEmptyProblem := {
  code := .listRec UnCons (.lam fun k => .true) (.lam fun k => .false)
  correct inp _ := by
    obtain ⟨_, _⟩ := inp <;> simp [Trm'.eval, Trm.eval, UnCons, Recursor.fold_eq]
}

/- # HARDER PROBLEMS-/

def SplitSolution : SplitProblem := {
  code := .listRec UnCons (.lam fun _ => .mkPair (.num 0) .nil) (.lam fun k => .mkPair (.fst (.var k)) (.fst (.snd (.var k))))
  correct inp pre := by
    induction inp with
    | nil => contradiction
    | cons a l _ => simp [Trm.eval, Trm'.eval, Recursor.fold_eq, UnCons]
}

/-! # Derivations via the vericoding combinators

Every combinator now takes the goal's postcondition as a parameter and asks for a proof `h`
that the value it builds satisfies it. So a step is `refine XTactic … ?_ … (fun _ _ => rfl)`:
the trailing `rfl` discharges `h` and, in doing so, fixes the `target` metavariables from the
goal — the job the conclusion's unification used to do under a bare `apply`. -/

def UnitSolution' : UnitProblem := by
  exact UnitTactic (fun _ _ => rfl)

#eval ListLanguage.Trm.pretty UnitSolution'.code

def NilSolution' : NilProblem := by
  exact NilTactic (fun _ _ => rfl)

#eval ListLanguage.Trm.pretty NilSolution'.code

def FstSolution' : FstProblem := by
  apply FstTactic
  apply IdentityTactic
  simp [Tpe.denote]

#eval ListLanguage.Trm.pretty FstSolution'.code

def SndSolution' : SndProblem := by
  apply SndTactic
  apply IdentityTactic
  simp [Tpe.denote]

#eval ListLanguage.Trm.pretty SndSolution'.code

def SwapSolution' (s : Tpe) : SwapProblem s := by
  unfold SwapProblem
  Vpair
  · apply SndTactic
    apply IdentityTactic
    simp
  · apply FstTactic
    apply IdentityTactic
    simp

#eval ListLanguage.Trm.pretty (SwapSolution' .nat).code

def ConsSolution' : ConsProblem := by
  apply ConsTactic
  Vpair
  · apply FstTactic
    apply IdentityTactic
    simp [Tpe.denote]
  · apply SndTactic
    apply IdentityTactic
    simp [Tpe.denote]

#eval ListLanguage.Trm.pretty ConsSolution'.code

def NumToListSolution' : NumToListProblem := by
  apply ConsTactic
  Vpair
  · apply IdentityTactic
    simp
  · apply NilTactic
    simp

#eval ListLanguage.Trm.pretty NumToListSolution'.code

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

#eval ListLanguage.Trm.pretty List123Solution'.code -- "(λ x0 : Unit => (λ x1 : Unit => ((λ x2 : Unit => 1)(x1), (λ x3 : Unit => (λ x4 : Unit => ((λ x5 : Unit => 2)(x4), (λ x6 : Unit => (λ x7 : Unit => ((λ x8 : Unit => 3)(x7), (λ x9 : Unit => [])(x7)))(x6).1 :: (λ x10 : Unit => ((λ x11 : Unit => 3)(x10), (λ x12 : Unit => [])(x10)))(x6).2)(x4)))(x3).1 :: (λ x13 : Unit => ((λ x14 : Unit => 2)(x13), (λ x15 : Unit => (λ x16 : Unit => ((λ x17 : Unit => 3)(x16), (λ x18 : Unit => [])(x16)))(x15).1 :: (λ x19 : Unit => ((λ x20 : Unit => 3)(x19), (λ x21 : Unit => [])(x19)))(x15).2)(x13)))(x3).2)(x1)))(x0).1 :: (λ x22 : Unit => ((λ x23 : Unit => 1)(x22), (λ x24 : Unit => (λ x25 : Unit => ((λ x26 : Unit => 2)(x25), (λ x27 : Unit => (λ x28 : Unit => ((λ x29 : Unit => 3)(x28), (λ x30 : Unit => [])(x28)))(x27).1 :: (λ x31 : Unit => ((λ x32 : Unit => 3)(x31), (λ x33 : Unit => [])(x31)))(x27).2)(x25)))(x24).1 :: (λ x34 : Unit => ((λ x35 : Unit => 2)(x34), (λ x36 : Unit => (λ x37 : Unit => ((λ x38 : Unit => 3)(x37), (λ x39 : Unit => [])(x37)))(x36).1 :: (λ x40 : Unit => ((λ x41 : Unit => 3)(x40), (λ x42 : Unit => [])(x40)))(x36).2)(x34)))(x24).2)(x22)))(x0).2)"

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

#eval ListLanguage.Trm.pretty AppendConstantSolution'.code

def AppendSolution' : AppendProblem := by
  apply ListRecTactic (Param (t:=.nat) Nat.one_pos UnCons)
  · simp
  · simp [Param, UnCons.depth_eq_zero_iff]
    pushpre
    simp
    apply ConsTactic
    Vpair
    · apply FstTactic
      apply IdentityTactic
      simp
    apply NilTactic
    simp
  · simp [Tpe.denote, dup, UnCons, Param, dup.map]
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

#eval ListLanguage.Trm.pretty AppendSolution'.code

def ConcatSolution' : ConcatProblem := by
  apply ListRecTactic (Param (t:=.list) Nat.one_pos UnCons)
  · simp
  · simp [Param, UnCons.depth_eq_zero_iff]
    pushpre
    apply FstTactic
    apply IdentityTactic
    simp
  · simp [Tpe.denote, dup, UnCons, Param, dup.map]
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

#eval ListLanguage.Trm.pretty ConcatSolution'.code

def SplitSolution' : SplitProblem := by
  apply ListRecTactic' UnCons
  · apply ContradictionTactic
    simp
  · simp [UnCons]
    Vpair
    · apply FstTactic
      apply IdentityTactic
      simp
    · apply SndTactic
      apply IdentityTactic
      simp

def ReverseSolution' : ReverseProblem := by
  apply ListRecTactic UnCons
  · simp
  · apply NilTactic
    simp
  simp [UnCons]
  pushpre
  apply RelaxPreTactic (fun _ => True)
  · simp
  apply AssocTactic
  simp [dup]
  apply ListRecTactic (Param (t:=.nat ⊗ .list) Nat.one_pos UnCons)
  · simp
  · simp [Param]
    pushpre
    apply ConsTactic
    simp
    Vpair
    · apply FstTactic
      apply FstTactic
      apply IdentityTactic
      simp
    · apply NilTactic
      simp
  · simp [Param, UnCons]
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

/-! # `vericode` smoke tests

The same problems, solved automatically by the `vericode` search over the `VericodeL` rule
set — no manual guidance. `ReverseSolution''` in particular exercises the full pipeline:
`listRec` → `pushpre` → `appList` (apply an append helper to the recursive result) → `introTac`
→ nested `listRec`. -/

def UnitSolution'' : UnitProblem := by vericode
def NilSolution'' : NilProblem := by vericode
def ConsSolution'' : ConsProblem := by vericode
def NumToListSolution'' : NumToListProblem := by vericode
def List123Solution'' : List123Problem := by vericode
def AppendConstantSolution'' : AppendConstantProblem := by vericode
def AppendSolution'' : AppendProblem := by vericode
def ReverseSolution'' : ReverseProblem := by vericode
def ConcatSolution'' : ConcatProblem := by vericode

#eval ListLanguage.Trm.pretty ReverseSolution''.code
