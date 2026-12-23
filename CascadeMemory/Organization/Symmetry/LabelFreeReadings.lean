/-!
# Label-free readings of a family of organizations

A family of organizations is disclosed under several distinctions: candidates are finite indices, organizations are
membership tables, and a kind names the distinction under which a group is disclosed (floor, plumbing, room, assembly).
Automorphisms may relabel candidates and groups and hold the kinds fixed; a reading is label-free when they preserve it.
Co-participation under a kind, or under some kind in a set, is label-free (`labelFree_coIn`, `labelFree_coInSome`).
An automorphism of the whole family that fixes `a` and sends `b` to `c` rules out the row `a ~ b`, `b ~ c`, `¬ a ~ c`
for every label-free reading (`no_row_of_auto`).

* Example 1: with only the floor organization no label-free reading satisfies the row (`floorOnly_no_row`,
  `floorOnly_no_row_wsx`); with the room and plumbing organizations co-participation under a non-floor kind does
  (`full_row`).  No automorphism then sends `w` to `x` (`full_no_swap`), although a swap that also relabels the kinds
  keeps every membership (`full_swap_if_kinds_free`).
* Example 2: a table that gives two walls the same memberships selects neither (`bath_cannot_select`); a further
  membership of `w1` selects it (`bathWet_selects`, `surr_selects`).  No single reading agrees with two different
  adjacency tables (`adj_not_determined`).
* Example 3: memberships that are possible separately need not be possible together (`individually_not_jointly`).
-/

namespace Cascade.Organization.Symmetry

/-- A family of organizations over candidates `M`: groups `G`, each disclosed under a
distinction kind `K`, with candidate membership. -/
structure MultiOrg (K M G : Type) where
  kind : G → K
  mem  : M → G → Bool

/-- A relabelling of candidates and groups preserving every membership and every
group's distinction kind (kinds are not relabelled). -/
structure Auto {K M G : Type} (X : MultiOrg K M G) where
  e : M → M
  f : G → G
  e_inv : M → M
  f_inv : G → G
  e_left : ∀ a, e_inv (e a) = a
  e_right : ∀ a, e (e_inv a) = a
  f_left : ∀ g, f_inv (f g) = g
  f_right : ∀ g, f (f_inv g) = g
  kind_pres : ∀ g, X.kind (f g) = X.kind g
  mem_pres : ∀ a g, X.mem (e a) (f g) = X.mem a g

/-- A reading of the family is label-free when every automorphism preserves it. -/
def LabelFree {K M G : Type} (R : MultiOrg K M G → M → M → Prop) : Prop :=
  ∀ (X : MultiOrg K M G) (φ : Auto X) (a b : M), R X (φ.e a) (φ.e b) ↔ R X a b

def Row {M : Type} (R : M → M → Prop) (a b c : M) : Prop := R a b ∧ R b c ∧ ¬ R a c

theorem no_row_of_auto {K M G : Type} (R : MultiOrg K M G → M → M → Prop) (hR : LabelFree R)
    (X : MultiOrg K M G) (φ : Auto X) {a b c : M} (ha : φ.e a = a) (hb : φ.e b = c) :
    ¬ Row (R X) a b c := by
  intro ⟨hab, _, hac⟩
  have h := (hR X φ a b).mpr hab
  rw [ha, hb] at h
  exact hac h

/-- Co-participation under a distinction kind `k`: both candidates are members of one
group disclosed under `k`. -/
def CoIn {K M G : Type} (X : MultiOrg K M G) (k : K) (a b : M) : Prop :=
  ∃ g, X.kind g = k ∧ X.mem a g = true ∧ X.mem b g = true

/-- Co-participation under some kind in a set `S` of kinds (kinds are fixed names, so
this is label-free). -/
def CoInSome {K M G : Type} (S : K → Bool) (X : MultiOrg K M G) (a b : M) : Prop :=
  ∃ k, S k = true ∧ CoIn X k a b

theorem labelFree_coIn {K M G : Type} (k : K) : LabelFree (fun (X : MultiOrg K M G) => CoIn X k) := by
  intro X φ a b
  constructor
  · rintro ⟨g, hg, ha, hb⟩
    refine ⟨φ.f_inv g, ?_, ?_, ?_⟩
    · have := φ.kind_pres (φ.f_inv g); rw [φ.f_right] at this; rw [← this]; exact hg
    · have := φ.mem_pres a (φ.f_inv g); rw [φ.f_right] at this; rw [← this]; exact ha
    · have := φ.mem_pres b (φ.f_inv g); rw [φ.f_right] at this; rw [← this]; exact hb
  · rintro ⟨g, hg, ha, hb⟩
    refine ⟨φ.f g, ?_, ?_, ?_⟩
    · rw [φ.kind_pres]; exact hg
    · rw [φ.mem_pres]; exact ha
    · rw [φ.mem_pres]; exact hb

theorem labelFree_coInSome {K M G : Type} (S : K → Bool) : LabelFree (CoInSome (M := M) (G := G) S) := by
  intro X φ a b
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, (labelFree_coIn (M := M) (G := G) k X φ a b).mp h⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, (labelFree_coIn (M := M) (G := G) k X φ a b).mpr h⟩

/-! ## Example 1: further organizations remove an automorphism

Candidates `w` (a wall assembly), `s` (the shower), `x` (another plumbing element).
Distinction kinds: `floor`, `plumbing`, `room` (and `assembly`, used in Example 2).
Groups: `F2` (kind floor), `Pl` (kind plumbing), `Bath` (kind room). Memberships:
`w ∈ F2 ∩ Bath`, `s ∈ F2 ∩ Pl ∩ Bath`, `x ∈ F2 ∩ Pl`. -/

inductive K3 | floor | plumbing | room | assembly deriving DecidableEq, Repr
inductive C3 | w | s | x deriving DecidableEq, Repr
inductive G3 | F2 | Pl | Bath deriving DecidableEq, Repr

def kind3 : G3 → K3 | .F2 => .floor | .Pl => .plumbing | .Bath => .room

/-- Only the floor organization has members. "Omitting" the room and plumbing
organizations is modelled by emptying their groups, not by removing them. -/
def floorOnly : MultiOrg K3 C3 G3 where
  kind := kind3
  mem := fun _ g => match g with
    | .F2 => true
    | _ => false

def full : MultiOrg K3 C3 G3 where
  kind := kind3
  mem := fun a g => match a, g with
    | _, .F2 => true
    | .s, .Pl => true | .x, .Pl => true
    | .w, .Bath => true | .s, .Bath => true
    | _, _ => false

def swapWX : C3 → C3 | .w => .x | .x => .w | .s => .s

def floorAuto : Auto floorOnly where
  e := swapWX
  f := id
  e_inv := swapWX
  f_inv := id
  e_left := by intro a; cases a <;> rfl
  e_right := by intro a; cases a <;> rfl
  f_left := fun _ => rfl
  f_right := fun _ => rfl
  kind_pres := fun _ => rfl
  mem_pres := by intro a g; cases a <;> cases g <;> rfl

theorem floorOnly_no_row (R : MultiOrg K3 C3 G3 → C3 → C3 → Prop) (hR : LabelFree R) :
    ¬ Row (R floorOnly) .s .w .x :=
  no_row_of_auto R hR floorOnly floorAuto rfl rfl

def swapSX : C3 → C3 | .s => .x | .x => .s | .w => .w

def floorAuto' : Auto floorOnly where
  e := swapSX
  f := id
  e_inv := swapSX
  f_inv := id
  e_left := by intro a; cases a <;> rfl
  e_right := by intro a; cases a <;> rfl
  f_left := fun _ => rfl
  f_right := fun _ => rfl
  kind_pres := fun _ => rfl
  mem_pres := by intro a g; cases a <;> cases g <;> rfl

theorem floorOnly_no_row_wsx (R : MultiOrg K3 C3 G3 → C3 → C3 → Prop) (hR : LabelFree R) :
    ¬ Row (R floorOnly) .w .s .x :=
  no_row_of_auto R hR floorOnly floorAuto' rfl rfl

theorem full_no_swap (φ : Auto full) : φ.e .w ≠ .x := by
  intro hw
  have hmem := φ.mem_pres .w .Bath
  have hk := φ.kind_pres .Bath
  rw [hw] at hmem
  revert hmem hk
  cases φ.f .Bath <;> simp [full, kind3]

/-- The swap of the groups `Pl` and `Bath`, which have different kinds. -/
def swapG : G3 → G3 | .Pl => .Bath | .Bath => .Pl | .F2 => .F2

theorem full_swap_if_kinds_free : ∀ a g, full.mem (swapWX a) (swapG g) = full.mem a g := by
  intro a g; cases a <;> cases g <;> rfl

theorem full_swap_changes_kind : full.kind (swapG .Bath) ≠ full.kind .Bath := by decide

def nonFloor : K3 → Bool | .floor => false | _ => true

theorem full_row : Row (CoInSome nonFloor full) .w .s .x := by
  refine ⟨⟨.room, rfl, .Bath, rfl, rfl, rfl⟩, ⟨.plumbing, rfl, .Pl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨k, hk, g, hg, h1, h2⟩
  cases g <;> simp [full] at h1 h2
  simp [full, kind3] at hg
  subst hg
  simp [nonFloor] at hk

theorem full_row_kinds :
    CoIn full .room .w .s ∧ ¬ CoIn full .plumbing .w .s ∧
    CoIn full .plumbing .s .x ∧ ¬ CoIn full .room .s .x := by
  refine ⟨⟨.Bath, rfl, rfl, rfl⟩, ?_, ⟨.Pl, rfl, rfl, rfl⟩, ?_⟩
  · rintro ⟨g, hg, h1, h2⟩; cases g <;> simp_all [full, kind3]
  · rintro ⟨g, hg, h1, h2⟩; cases g <;> simp_all [full, kind3]

/-! ## Example 2: selecting one of two candidates with overlapping memberships -/

inductive C4 | w1 | w2 | s deriving DecidableEq, Repr
inductive G4 | F2 | Pl | Bath | Surr deriving DecidableEq, Repr

def kind4 : G4 → K3 | .F2 => .floor | .Pl => .plumbing | .Bath => .room | .Surr => .assembly

/-- Both walls on the second floor and in the bathroom; the shower in the bathroom and
in plumbing; the assembly group is empty. -/
def bath : MultiOrg K3 C4 G4 where
  kind := kind4
  mem := fun a g => match a, g with
    | _, .F2 => true
    | .s, .Pl => true
    | _, .Bath => true
    | _, _ => false

def swapW : C4 → C4 | .w1 => .w2 | .w2 => .w1 | .s => .s

def bathAuto : Auto bath where
  e := swapW
  f := id
  e_inv := swapW
  f_inv := id
  e_left := by intro a; cases a <;> rfl
  e_right := by intro a; cases a <;> rfl
  f_left := fun _ => rfl
  f_right := fun _ => rfl
  kind_pres := fun _ => rfl
  mem_pres := by intro a g; cases a <;> cases g <;> rfl

theorem bath_cannot_select (R : MultiOrg K3 C4 G4 → C4 → C4 → Prop) (hR : LabelFree R) :
    R bath .w1 .s ↔ R bath .w2 .s :=
  (hR bath bathAuto .w1 .s).symm

theorem bath_room_both : CoIn bath .room .w1 .s ∧ CoIn bath .room .w2 .s :=
  ⟨⟨.Bath, rfl, rfl, rfl⟩, ⟨.Bath, rfl, rfl, rfl⟩⟩

/-- The table `bath` with `w1` also in the plumbing organization. -/
def bathWet : MultiOrg K3 C4 G4 where
  kind := kind4
  mem := fun a g => match a, g with
    | _, .F2 => true
    | .s, .Pl => true | .w1, .Pl => true
    | _, .Bath => true
    | _, _ => false

theorem bathWet_selects : CoIn bathWet .plumbing .w1 .s ∧ ¬ CoIn bathWet .plumbing .w2 .s := by
  refine ⟨⟨.Pl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨g, hg, h1, h2⟩; cases g <;> simp_all [bathWet, kind4]

theorem adj_not_determined (X : MultiOrg K3 C4 G4) (Φ : MultiOrg K3 C4 G4 → C4 → C4 → Prop) :
    ¬ ((∀ a b, Φ X a b ↔ (a = .w1 ∧ b = .s)) ∧ (∀ a b, Φ X a b ↔ (a = .w2 ∧ b = .s))) := by
  rintro ⟨h1, h2⟩
  have := (h2 .w1 .s).mp ((h1 .w1 .s).mpr ⟨rfl, rfl⟩)
  cases this.1

/-- The table `bath` with a further organization of kind `assembly`, whose members are `w1` and `s`. -/
def bathSurr : MultiOrg K3 C4 G4 where
  kind := kind4
  mem := fun a g => match a, g with
    | _, .F2 => true
    | .s, .Pl => true
    | _, .Bath => true
    | .w1, .Surr => true | .s, .Surr => true
    | _, _ => false

theorem surr_selects : CoIn bathSurr .assembly .w1 .s ∧ ¬ CoIn bathSurr .assembly .w2 .s := by
  refine ⟨⟨.Surr, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨g, hg, h1, h2⟩; cases g <;> simp_all [bathSurr, kind4]

theorem bathSurr_no_swap (φ : Auto bathSurr) (hs : φ.e .s = .s) : φ.e .w1 ≠ .w2 := by
  intro hw
  have h := (labelFree_coIn (M := C4) (G := G4) K3.assembly bathSurr φ .w1 .s).mpr surr_selects.1
  rw [hw, hs] at h
  exact surr_selects.2 h

/-! ## Example 3: separately possible memberships need not coexist

An account family assigns to one candidate `w` a room group and a floor group. -/

inductive Room | bath | kitchen deriving DecidableEq, Repr
inductive Floor | one | two deriving DecidableEq, Repr

/-- Admitted accounts (joint): bathroom on floor two, kitchen on floor one. -/
def joint : Room → Floor → Bool
  | .bath, .two => true
  | .kitchen, .one => true
  | _, _ => false

def roomPossible (r : Room) : Bool := joint r .one || joint r .two
def floorPossible (f : Floor) : Bool := joint .bath f || joint .kitchen f

theorem joint_bath_two : ∀ r f, joint r f = true → r = .bath → f = .two := by
  intro r f h hr; subst hr; cases f <;> simp_all [joint]

theorem individually_not_jointly :
    roomPossible .bath = true ∧ floorPossible .one = true ∧ joint .bath .one = false ∧
    joint .bath .two = «true» := by decide

end Cascade.Organization.Symmetry
