import LeanZKCEC.Blueprint.Soundness

namespace LeanZKCEC

namespace Blueprint

namespace Counterexample

def allBools : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBools n).flatMap fun bs => [false :: bs, true :: bs]

def assign (vs : VarList) (bs : List Bool) : Assignment :=
  fun v => (List.lookup v (vs.zip bs)).getD false

def bruteSat (Φ : CNF) (vs : VarList) : Bool :=
  (allBools vs.length).any fun bs => decide (Φ.Sat (assign vs bs))

def findModel (Φ : CNF) (vs : VarList) : Option (List Bool) :=
  (allBools vs.length).find? fun bs => decide (Φ.Sat (assign vs bs))

def extendsTo (Φ : CNF) (fixed : Assignment) (S free : VarList) : Bool :=
  (allBools free.length).any fun bs =>
    decide (Φ.Sat (fun v => if v ∈ S then fixed v else assign free bs v))

def bitStr (b : Bool) : String := if b then "1" else "0"

def litStr (l : Literal) : String :=
  if l.pos then s!"x{l.var}" else s!"¬x{l.var}"

def varList (S : VarSet) : VarList :=
  (List.range (S.sup id + 1)).filter fun v => decide (v ∈ S)

def clauseLits (c : Clause) : LitList :=
  (varList c.vars).flatMap fun v =>
    [⟨v, true⟩, ⟨v, false⟩].filter fun l => decide (l ∈ c)

def clauseStr (c : Clause) : String :=
  if c = ∅ then "⊥"
  else "(" ++ " v ".intercalate ((clauseLits c).map litStr) ++ ")"

def decodeClause (n k : ℕ) : Clause :=
  ((List.range n).flatMap fun v =>
    (if k.testBit (2 * v) then [(⟨v, true⟩ : Literal)] else []) ++
    (if k.testBit (2 * v + 1) then [(⟨v, false⟩ : Literal)] else [])).toFinset

def clauses (Φ : CNF) : List Clause :=
  let n := Φ.vars.sup id + 1
  ((List.range (2 ^ (2 * n))).map
    (decodeClause n)).filter fun c => decide (c ∈ Φ)

def models (Φ : CNF) : List Assignment :=
  let vs := varList Φ.vars
  let f := fun bs => decide (Φ.Sat (assign vs bs))
  ((allBools vs.length).filter f).map (assign vs)


def asgStr (vs : VarList) (ω : Assignment) : String :=
  " ".intercalate (vs.map fun v => s!"x{v}={bitStr (ω v)}")

def printCNF (name : String) (Φ : CNF) : IO Unit := do
  let cs := clauses Φ
  IO.println s!"{name}: {cs.length} clauses with variables: {varList Φ.vars}"
  for c in cs do
    IO.println s!"  {clauseStr c}"

def printModels (name : String) (Φ : CNF) : IO Unit := do
  let ms := models Φ
  IO.print s!"{name}: {ms.length} models, "
  if ms.length > 0 then
    IO.println s!"SAT!"
  else
    IO.println "UNSAT!"
  for ω in ms do
    IO.println s!"  {asgStr (varList Φ.vars) ω}"

-- x2 = x0 ∧ x1
def spec : Circuit := {
  inputs := [0, 1],
  outputs := [2],
  gates := [(2, .and 0 1)]
}

-- x3 = x1 ∧ x1 = x1
def impl : Circuit := {
  inputs := [0, 1],
  outputs := [3],
  gates := [(3, .and 1 1)]
}

def I : Miter.Interface := Miter.Interface.ofCircuits spec impl

#eval I

def Φsec : CNF := tseitin impl ∪ {{⟨0, true⟩}}

#eval do
  printCNF "(tseitin spec)" (tseitin spec)
  printCNF "outClause" {I.outClause}
  printCNF "Φio" I.Φio
  printCNF "Φpub" I.Φpub
  printCNF "(tseitin impl)" (tseitin impl)
  printCNF "Φsec" Φsec

#eval do
  printModels "(tseitin spec)" (tseitin spec)
  printModels "Φpub" I.Φpub
  IO.println "\nhonest:"
  printModels "(tseitin impl)" (tseitin impl)
  printModels "Φpub ∪ (tseitin impl)" (I.Φpub ∪ tseitin impl)
  IO.println "\nmalicious:"
  printModels "Φsec" Φsec
  printModels "Φpub ∪ Φsec" (I.Φpub ∪ Φsec)

def table : List (Bool × Bool × List Bool × List Bool × Bool) :=
  (allBools 2).map fun bs =>
    let ω := assign [0, 1] bs
    (ω 0, ω 1, spec.eval ω, impl.eval ω, extendsTo Φsec ω [0, 1] [3])

#eval do
  IO.println "x0 x1 | spec | impl | Φsec Sat?"
  IO.println table

-- P2
#guard bruteSat (I.Φpub ∪ Φsec) [0, 1, 2, 3, 4] = false

-- P3
#guard bruteSat Φsec [0, 1, 3] = true

-- P4
#guard Φsec.vars ∩ I.Φpub.vars ⊆ I.ioVars

-- If we're being honest...
#guard bruteSat (I.Φpub ∪ tseitin impl) [0, 1, 2, 3, 4] = true

theorem Φsec_not_total : ¬Total I Φsec := by
  unfold Total
  simp
  let ω := assign [0, 1] [false, true]
  use ω
  simp_all [Φsec, ω, tseitin, tseitinGates, CNF.ProjSat, impl, Literal.eval,
            CNF.Sat, Clause.Sat, Tseitin.gateClauses, I, spec, Set.EqOn,
            assign]

theorem Φimpl_total : Total I (tseitin impl) := by
  apply Blueprint.total_tseitin
  · simp [Circuit.WellFormed, impl, GatesWellFormed, Gate.args, Circuit.IsWire]
  · simp [impl, I, spec]

end Counterexample

end Blueprint

end LeanZKCEC
