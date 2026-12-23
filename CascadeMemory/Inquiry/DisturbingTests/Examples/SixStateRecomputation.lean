/-!
# Six states and three Boolean tests

An exhaustive computation, evaluated and not proved. It finds the partitions given by fixed lists of every length
(breadth-first search on the finite configuration graph: current states and transcript partition), and the adaptive
settleability of each Boolean target as a least fixpoint over reachable cells. Fixed lists give 12 partitions, and
none refines that of the adaptive strategy `treePart`. Yet the same 34 of the 64 Boolean targets are settled by
strategies and by fixed lists.
-/

namespace Cascade.Inquiry.DisturbingTests.Examples.SixStateRecomputation

def rd : Nat → Nat → Nat
  | 0, s => [0,0,0,1,1,0].getD s 0
  | 1, s => [0,1,0,1,1,0].getD s 0
  | _, s => [0,0,1,0,0,1].getD s 0

def ef : Nat → Nat → Nat
  | 0, s => [5,1,0,4,0,5].getD s 0
  | 1, s => [1,0,3,5,4,1].getD s 0
  | _, s => [5,5,2,4,5,2].getD s 0

def tests : List Nat := [0,1,2]
def origs : List Nat := List.range 6

/-- relabel by first occurrence -/
def normalize (keys : List (Nat × Nat)) : List Nat :=
  let rec go (ks : List (Nat × Nat)) (seen : List (Nat × Nat)) : List Nat :=
    match ks with
    | [] => []
    | k :: rest =>
      match seen.idxOf? k with
      | some i => i :: normalize.go rest seen
      | none => seen.length :: normalize.go rest (seen ++ [k])
  go keys []

abbrev Config := List Nat × List Nat   -- current states, partition labels

def stepC (e : Nat) (c : Config) : Config :=
  let cur := c.1
  let lab := c.2
  (cur.map (ef e), normalize ((lab.zip cur).map fun (l, s) => (l, rd e s)))

partial def bfs (frontier : List Config) (seen : List Config) : List Config :=
  match frontier with
  | [] => seen
  | c :: rest =>
    let nexts := (tests.map fun e => stepC e c).filter fun d => !(seen.contains d) && !(rest.contains d)
    bfs (rest ++ nexts.eraseDups) (seen ++ nexts.eraseDups)

def init : Config := (origs, origs.map fun _ => 0)

def fixedParts : List (List Nat) := ((bfs [init] [init]).map (·.2)).eraseDups

/-- The partition of the strategy: test `0`; on reading `0` test `2`, on reading `1` test `0` again. -/
def treePart : List Nat := [0,1,1,2,3,0]   -- {0,5},{1,2},{3},{4}

def refines (p q : List Nat) : Bool :=
  origs.all fun i => origs.all fun j => (p.getD i 0 != p.getD j 0) || (q.getD i 0 == q.getD j 0)

def tgt (f : Nat) (i : Nat) : Bool := (f >>> i) % 2 == 1

def fixedSettles (f : Nat) : Bool :=
  fixedParts.any fun p => refines p (origs.map fun i => if tgt f i then 1 else 0)

/-- cells: sorted lists of (orig, cur) -/
abbrev Cell := List (Nat × Nat)

def split (e : Nat) (c : Cell) : List Cell :=
  [0,1].map (fun y => (c.filter fun (_, s) => rd e s == y).map fun (o, s) => (o, ef e s))
    |>.filter (· ≠ [])

partial def reach (frontier : List Cell) (seen : List Cell) : List Cell :=
  match frontier with
  | [] => seen
  | c :: rest =>
    let nexts := ((tests.flatMap fun e => split e c).filter fun d => !(seen.contains d)).eraseDups
    reach (rest ++ nexts) (seen ++ nexts)

def cell0 : Cell := origs.map fun i => (i, i)
def cells : List Cell := reach [cell0] [cell0]

def constOn (f : Nat) (c : Cell) : Bool :=
  match c with
  | [] => true
  | (o, _) :: _ => c.all fun (o', _) => tgt f o' == tgt f o

partial def fixpt (f : Nat) (settled : List Cell) : List Cell :=
  let s' := cells.filter fun c => settled.contains c || constOn f c ||
    tests.any fun e => (split e c).all fun d => settled.contains d
  if s'.length == settled.length then settled else fixpt f s'

def adaptiveSettles (f : Nat) : Bool := (fixpt f []).contains cell0

#eval fixedParts.length                               -- 12
#eval fixedParts.any fun p => refines p treePart      -- false
#eval ((List.range 64).filter adaptiveSettles).length -- 34
#eval ((List.range 64).filter fixedSettles).length    -- 34
#eval (List.range 64).all fun f => adaptiveSettles f == fixedSettles f
#eval cells.length
-- the cells after test `0`, from which `treePart` can be read off
#eval (split 0 cell0).map fun c => c
end Cascade.Inquiry.DisturbingTests.Examples.SixStateRecomputation
