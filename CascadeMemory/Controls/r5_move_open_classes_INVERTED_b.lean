/-
# Negative control: moving one bearer's open classes into a perspective of their own

This file must fail to compile.  It is `CascadeMemory/Organization/CellScope/Examples/MoveOpenClasses.lean`
with guard (b) inverted: it asserts that the marker for "is 21 sealed?" in layout SM is not `listed`.  That the
guard fails shows that (b) tests the defect described there.  The other guards pass.

A record can leave a class open for a bearer, while an organization has only "in" and "not in".  Within one
classification an open class is read as a class the bearer is not in.  If the classes open for a bearer are
moved into a perspective of their own, the bearer has no class there and the marker reports it.

Record (one perspective, venting, with non-exclusive classes C0 atmospheric, C1 power-vented, C2 sealed):
  bearer 20: not in C0 (decided); C1 and C2 open.
  bearer 21: not in C0 (decided); in C1 (decided); C2 open.
Open memberships are encoded as `false`.

  S0 — as recorded, one perspective:            np = 1, ks = [0, 0, 0]; class blobs C0=2, C1=3, C2=4
  SM — bearer 20's open classes {C1, C2} moved
       into a perspective of their own (p1):    np = 2, ks = [0, 1, 1]; class blobs C0=3, C1=4, C2=5
  SR — one perspective per class (refinement):  np = 3, ks = [0, 1, 2]; class blobs C0=4, C1=5, C2=6

  (a) SM, "is 20 sealed?": marker `unclassifiedAlong [(1, [20])]`.  The move works for the bearer whose open
      classes were moved.
  (b) SM, "is 21 sealed?": marker `listed`, verdict determined no.  Bearer 21's OPEN membership in C2 sits in a
      moved perspective where 21 has a decided class (C1), so it is read as "not in" with no flag.  Moving the
      open classes of one bearer does not make the record faithful for other bearers whose open classes overlap
      but differ; what is missing is the condition that in each new perspective the record, for each bearer,
      either decides every class or places it in none.
      The same marker results if the move is done for 21 first ({C2} alone) and then for 20 ({C1, C2}),
      since that ends in SM's layout (with an empty perspective).
  (c) SR, "is 21 sealed?": marker `unclassifiedAlong [(2, [21])]`.  One perspective per class repairs (b).
  (d) SM, "is 20 atmospheric?": marker `unclassifiedAlong [(0, [20])]`.  A DECIDED negative (20 not in C0) is
      flagged once C0 is alone in p0.  This marks too much but certifies nothing false; an explicit "not" class
      avoids it.
  (e) S0, "is 21 sealed?": `listed`, determined no: the open membership read as "not in" within one
      classification.

The guards on `cellScope` do not depend on the polar route answering; those on `vs` do.
-/
import Cascade.AskScoped

open Cascade Cascade.Answer Organization.CellGen

namespace R5MoveOpen

def clsM : ℕ → ℕ → Bool
  | 1, b => b == 21     -- C1 power-vented: 21 decided in
  | _, _ => false       -- C0: nobody; C2: open for 20 and 21, encoded as not-in

def S0 : Spec := ⟨1, [0, 0, 0], [20, 21], clsM⟩
def SM : Spec := ⟨2, [0, 1, 1], [20, 21], clsM⟩
def SR : Spec := ⟨3, [0, 1, 2], [20, 21], clsM⟩

def Iw (S : Spec) (b : ℕ) : Input := ⟨1, [[some b]], S.org, [], [], [], []⟩
def inBlob (X : ℕ) : Question := ⟨.denotes (.d 0), .constituent X (.d 0)⟩

def vs (o : Out PolarRoute Verdict × CellScope) : Option (Verdict × CellScope) :=
  match o.1 with
  | .answered v _ => some (v, o.2)
  | .refused _ => none

def no : Verdict := .determined .no

-- (a)
#guard SM.cellScope (Iw SM 20) (inBlob 5) == .unclassifiedAlong [(1, [20])]
-- (b)
#guard SM.cellScope (Iw SM 21) (inBlob 5) != .listed  -- INVERTED CONTROL: must fail
#guard vs (askCellScoped SM (Iw SM 21) (inBlob 5)) == some (no, .listed)
-- (b') per-bearer moves in the other order: 21's {C2} to p1, then 20's {C1, C2} to p2 (p1 left empty)
def SM' : Spec := ⟨3, [0, 2, 2], [20, 21], clsM⟩
#guard SM'.cellScope (Iw SM' 21) (inBlob 6) == .listed
-- (c)
#guard SR.cellScope (Iw SR 21) (inBlob 6) == .unclassifiedAlong [(2, [21])]
-- (d)
#guard SM.cellScope (Iw SM 20) (inBlob 3) == .unclassifiedAlong [(0, [20])]
-- (e)
#guard S0.cellScope (Iw S0 21) (inBlob 4) == .listed

end R5MoveOpen
