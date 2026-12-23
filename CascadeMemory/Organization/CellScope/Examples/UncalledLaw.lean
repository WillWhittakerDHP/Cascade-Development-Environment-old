import Cascade.AskScoped

/-!
# The marker reads the laws nobody calls

`Spec.cellScope` reads the keys of *every* definitional law of the input (`Cascade.Reference.relevantKeys` includes
`lawKeys I.laws`), not only of the laws the question or a constraint calls.  So `unclassifiedAlong` can name a
perspective that only an uncalled law reads.  `Listing.cellScopeC` follows the calls.

The classification has two perspectives, fuel (gas 0, electric 1) and venting (atmospheric 2); 10, 11 and 12 are listed,
and 11 is electric and in no venting class.  "Is description 0, which is 11, gas?" reads only fuel, and the one law,
which nothing calls, reads atmospheric (blob 5).  The marker is `unclassifiedAlong [(1, [11])]`; without the law it is
`listed`.
-/

open Cascade Organization.CellGen

namespace Cascade.Organization.CellScope.Examples.UncalledLaw

def cls : ℕ → ℕ → Bool
  | 0, b => b == 10 || b == 13
  | 1, b => b == 11
  | 2, b => b == 10
  | _, _ => false

def S : Spec := ⟨2, [0, 0, 1], [10, 11, 12], cls⟩

def atmLaw : Law := { arity := 1, body := .constituent 5 (.v 0) }

/-- one description with candidate 11; no reports, no constraints; one uncalled law -/
def IL : Input := ⟨1, [[some 11]], S.org, [], [], [], [atmLaw]⟩
/-- `IL` without the law -/
def I0 : Input := ⟨1, [[some 11]], S.org, [], [], [], []⟩

def isGas : Question := ⟨.denotes (.d 0), .constituent 3 (.d 0)⟩

#guard S.readPersps IL isGas == [0, 1]
#guard S.cellScope IL isGas == .unclassifiedAlong [(1, [11])]
#guard S.cellScope UncalledLaw.I0 isGas == .listed

end Cascade.Organization.CellScope.Examples.UncalledLaw
