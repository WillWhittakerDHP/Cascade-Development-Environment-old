/-!
# Compatible assembly, derived coordinates, hiding and replacement

Fix types of *formed presents* `X₁ X₂ Wh` (an element is an already-formed present), boundary maps into a type `K` of
boundary descriptions, and readings `π₁ : Wh → X₁`, `π₂ : Wh → X₂` of a larger account's presents.  The word "present"
suggests an interpretation only: no time or dynamics is assumed.

* `Compat`: two presents *match* when their boundaries agree (the pullback `X₁ ×_K X₂`).
* `Reconstructs`: every matching pair is the pair of readings of ONE larger present (the shared witness).  Pairwise
  possibility does not give this (`coarse_not_reconstructs`).  Together with `ReadsMatch` it says that the square of
  readings and boundaries is a weak pullback (`BeckChevalley.bc_iff_weakPullback`).
* `reconstructs_iff_mixingClosed`: when the readings match and are onto, reconstruction is mixing closure at the key
  `b₁ ∘ π₁`.
* `Ext`: extension by a derived coordinate, through the graph of a function or through an implicit relation.
* Hiding and replacement: an outer context sees an inner account only through its *boundary image* `Img`; replacement is
  exact iff the images are equal, over the class of all outer contexts that read the inner account through the boundary
  (`replace_exact_iff_image_eq`).

That regrouping three parts along two boundaries changes nothing is `Cascade.Assembly.join_assoc`.
-/

set_option autoImplicit false

namespace Cascade.Assembly.Compatibility

universe u v w x

/-! ## 1. Compatible assembly -/

section Assembly

variable {X₁ : Type u} {X₂ : Type v} {K : Type w}

/-- Two formed presents *match* at their boundaries (the pullback condition). -/
def Compat (b₁ : X₁ → K) (b₂ : X₂ → K) (x₁ : X₁) (x₂ : X₂) : Prop := b₁ x₁ = b₂ x₂

/-- **Reconstruction.**  Every matching pair of presents is the pair of readings of a single
present of the larger account `Wh`: the matching pair has a *shared witness*. -/
def Reconstructs {Wh : Type x} (b₁ : X₁ → K) (b₂ : X₂ → K) (π₁ : Wh → X₁) (π₂ : Wh → X₂) : Prop :=
  ∀ (x₁ : X₁) (x₂ : X₂), Compat b₁ b₂ x₁ x₂ → ∃ w : Wh, π₁ w = x₁ ∧ π₂ w = x₂

/-- Readings of one larger present always match: restriction yields a compatible pair.  This is the
*soundness* hypothesis tying the boundaries to the larger account. -/
def ReadsMatch {Wh : Type x} (b₁ : X₁ → K) (b₂ : X₂ → K) (π₁ : Wh → X₁) (π₂ : Wh → X₂) : Prop :=
  ∀ w : Wh, Compat b₁ b₂ (π₁ w) (π₂ w)

/-- Mixing closure at the key `key`: two presents of the larger account with the same key can have their
readings swapped. -/
def MixingClosed {Wh : Type x} (key : Wh → K) (π₁ : Wh → X₁) (π₂ : Wh → X₂) : Prop :=
  ∀ w w' : Wh, key w = key w' → ∃ w'' : Wh, key w'' = key w ∧ π₁ w'' = π₁ w ∧ π₂ w'' = π₂ w'

/-- Reconstruction implies mixing closure at the key `b₁ ∘ π₁`; no surjectivity is needed. -/
theorem mixingClosed_of_reconstructs {Wh : Type x} {b₁ : X₁ → K} {b₂ : X₂ → K}
    {π₁ : Wh → X₁} {π₂ : Wh → X₂} (hm : ReadsMatch b₁ b₂ π₁ π₂)
    (hr : Reconstructs b₁ b₂ π₁ π₂) : MixingClosed (fun w => b₁ (π₁ w)) π₁ π₂ := by
  intro w w' hk
  have hc : Compat b₁ b₂ (π₁ w) (π₂ w') := by
    show b₁ (π₁ w) = b₂ (π₂ w')
    have h1 : b₁ (π₁ w') = b₂ (π₂ w') := hm w'
    have h2 : b₁ (π₁ w) = b₁ (π₁ w') := hk
    exact h2.trans h1
  obtain ⟨w'', h1, h2⟩ := hr _ _ hc
  refine ⟨w'', ?_, h1, h2⟩
  show b₁ (π₁ w'') = b₁ (π₁ w)
  rw [h1]

/-- That the readings are onto is used only from mixing closure to reconstruction. -/
theorem reconstructs_iff_mixingClosed {Wh : Type x} {b₁ : X₁ → K} {b₂ : X₂ → K}
    {π₁ : Wh → X₁} {π₂ : Wh → X₂} (hm : ReadsMatch b₁ b₂ π₁ π₂)
    (s₁ : ∀ x₁, ∃ w, π₁ w = x₁) (s₂ : ∀ x₂, ∃ w, π₂ w = x₂) :
    Reconstructs b₁ b₂ π₁ π₂ ↔ MixingClosed (fun w => b₁ (π₁ w)) π₁ π₂ := by
  refine ⟨mixingClosed_of_reconstructs hm, fun hc => ?_⟩
  intro x₁ x₂ hx
  obtain ⟨w, hw⟩ := s₁ x₁
  obtain ⟨w', hw'⟩ := s₂ x₂
  have hk : b₁ (π₁ w) = b₁ (π₁ w') := by
    have h1 : b₁ (π₁ w') = b₂ (π₂ w') := hm w'
    have h2 : b₁ (π₁ w) = b₂ x₂ := by rw [hw]; exact hx
    rw [h1, hw']
    exact h2
  obtain ⟨w'', _, h1, h2⟩ := hc w w' hk
  exact ⟨w'', h1.trans hw, h2.trans hw'⟩

/-- With onto matching readings, a boundary key that determines the larger present therefore reconstructs. -/
theorem mixingClosed_of_injective {Wh : Type x} {key : Wh → K} (π₁ : Wh → X₁) (π₂ : Wh → X₂)
    (hi : ∀ w w', key w = key w' → w = w') : MixingClosed key π₁ π₂ := by
  intro w w' hk
  have : w = w' := hi w w' hk
  subst this
  exact ⟨w, rfl, rfl, rfl⟩

end Assembly

/-! ### Pairwise possibility is not a joint witness; a finer boundary repairs it

The larger account is two perfectly correlated bits (`Wh = Bool`, both components read the same bit). -/

section Adverse

/-- With the *coarse* boundary (everything has the same boundary `()`) the components of the
correlated account match pairwise but are not reconstructed: `true`/`false` match, yet no larger
present reads `true` on the left and `false` on the right. -/
theorem coarse_not_reconstructs :
    ¬ Reconstructs (X₁ := Bool) (X₂ := Bool) (K := Unit) (Wh := Bool)
        (fun _ => ()) (fun _ => ()) (fun w => w) (fun w => w) := by
  intro h
  obtain ⟨w, h1, h2⟩ := h true false rfl
  have h3 : true = false := h1.symm.trans h2
  exact absurd h3 (by decide)

/-- The coarse boundary is nevertheless *sound* (`ReadsMatch`): the failure is exactly that of the
boundary, not of the larger account. -/
theorem coarse_readsMatch :
    ReadsMatch (X₁ := Bool) (X₂ := Bool) (K := Unit) (Wh := Bool)
      (fun _ => ()) (fun _ => ()) (fun w => w) (fun w => w) := fun _ => rfl

/-- With the finer boundary `id` the same larger account is reconstructed. -/
theorem fine_reconstructs :
    Reconstructs (X₁ := Bool) (X₂ := Bool) (K := Bool) (Wh := Bool)
      (fun x => x) (fun x => x) (fun w => w) (fun w => w) := by
  intro x₁ x₂ h
  exact ⟨x₁, rfl, h⟩

end Adverse

/-! ## 2. Derived-condition extension -/

section Extension

variable {P : Type u} {E : Type v}

/-- Adjoin a derived coordinate `e : E` to the presents of `Φ` by a relation `Δ`. -/
def Ext (Φ : P → Prop) (Δ : P → E → Prop) : P × E → Prop := fun q => Φ q.1 ∧ Δ q.1 q.2

/-- The extension is realizable exactly when some formed present has a completion. -/
theorem ext_realizable_iff (Φ : P → Prop) (Δ : P → E → Prop) :
    (∃ q, Ext Φ Δ q) ↔ ∃ p, Φ p ∧ ∃ e, Δ p e := by
  constructor
  · rintro ⟨⟨p, e⟩, h1, h2⟩
    exact ⟨p, h1, e, h2⟩
  · rintro ⟨p, h1, e, h2⟩
    exact ⟨(p, e), h1, h2⟩

/-- **Graph extension is conservative.**  When the relation is the graph of a function `g`, the
extended presents are in bijection with the formed presents (`fst` and `p ↦ (p, g p)`). -/
theorem ext_graph_conservative (Φ : P → Prop) (g : P → E) :
    (∀ p, Φ p → Ext Φ (fun p e => e = g p) (p, g p)) ∧
    (∀ q, Ext Φ (fun p e => e = g p) q → Φ q.1 ∧ q = (q.1, g q.1)) := by
  refine ⟨fun p hp => ⟨hp, rfl⟩, ?_⟩
  rintro ⟨p, e⟩ ⟨h1, h2⟩
  exact ⟨h1, by show (p, e) = (p, g p); rw [show e = g p from h2]⟩

/-- **Implicit extension need not be conservative.**  An implicit relation can have no completion at
a formed present (here `Δ` is never satisfied): `Φ` is realizable and `Ext Φ Δ` is not. -/
theorem ext_implicit_no_completion :
    (∃ p : Unit, (fun _ : Unit => True) p) ∧
      ¬ ∃ q, Ext (fun _ : Unit => True) (fun (_ : Unit) (_ : Bool) => False) q := by
  refine ⟨⟨(), trivial⟩, ?_⟩
  rintro ⟨q, _, h⟩
  exact h

/-- **Implicit extension can have several completions** at one formed present. -/
theorem ext_implicit_two_completions :
    Ext (fun _ : Unit => True) (fun (_ : Unit) (_ : Bool) => True) ((), true) ∧
    Ext (fun _ : Unit => True) (fun (_ : Unit) (_ : Bool) => True) ((), false) ∧
    (((), true) : Unit × Bool) ≠ ((), false) :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, by simp⟩

end Extension

/-! ## 3. Hiding and replacement: what an outer context can see of an inner account -/

section Replacement

variable {X : Type u} {K : Type v}

/-- The boundary image of an inner account: boundary values some formed inner present has. -/
def Img (b : X → K) (k : K) : Prop := ∃ x : X, b x = k

/-- An outer context reading the inner account only through the boundary: an outer family `Y` with
boundary `c : Y → K` and a requirement `Q y k` on an outer present and the boundary value. The
assembled account has the realizable presents `(y, x)` with `c y = b x` and `Q y (b x)`. -/
def Assembled {Y : Type w} (c : Y → K) (Q : Y → K → Prop) (b : X → K) : Prop :=
  ∃ (y : Y) (x : X), c y = b x ∧ Q y (b x)

/-- Realizability of the assembled account depends on the inner account only through its boundary
image. -/
theorem assembled_iff_img {Y : Type w} (c : Y → K) (Q : Y → K → Prop) (b : X → K) :
    Assembled c Q b ↔ ∃ (y : Y) (k : K), c y = k ∧ Q y k ∧ Img b k := by
  constructor
  · rintro ⟨y, x, h1, h2⟩
    exact ⟨y, b x, h1, h2, x, rfl⟩
  · rintro ⟨y, k, h1, h2, x, hx⟩
    subst hx
    exact ⟨y, x, h1, h2⟩

variable {X' : Type x}

/-- **Exact replacement.**  Replacing an inner account by another with the same boundary image
changes no assembled realizability. -/
theorem replace_exact {Y : Type w} (c : Y → K) (Q : Y → K → Prop) (b : X → K) (b' : X' → K)
    (h : ∀ k, Img b k ↔ Img b' k) : Assembled c Q b ↔ Assembled c Q b' := by
  rw [assembled_iff_img, assembled_iff_img]
  constructor
  · rintro ⟨y, k, h1, h2, h3⟩
    exact ⟨y, k, h1, h2, (h k).1 h3⟩
  · rintro ⟨y, k, h1, h2, h3⟩
    exact ⟨y, k, h1, h2, (h k).2 h3⟩

/-- **Sound replacement (one-sided).**  Replacing an inner account by one whose boundary image is
contained in the original's preserves realizability of the assembled account. -/
theorem replace_sound {Y : Type w} (c : Y → K) (Q : Y → K → Prop) (b : X → K) (b' : X' → K)
    (h : ∀ k, Img b' k → Img b k) : Assembled c Q b' → Assembled c Q b := by
  rw [assembled_iff_img, assembled_iff_img]
  rintro ⟨y, k, h1, h2, h3⟩
  exact ⟨y, k, h1, h2, h k h3⟩

/-- **Equality of boundary images is necessary and sufficient for exact replacement over the class
of all outer contexts that read the inner account through the boundary.**  (Necessity uses the one
outer present `Unit` that selects a single boundary value; the class of contexts is that of the
statement, not all conceivable contexts.) -/
theorem replace_exact_iff_image_eq (b : X → K) (b' : X' → K) :
    (∀ (Y : Type) (c : Y → K) (Q : Y → K → Prop), Assembled c Q b ↔ Assembled c Q b') ↔
      ∀ k, Img b k ↔ Img b' k := by
  constructor
  · intro h k
    have h1 := h Unit (fun _ => k) (fun _ _ => True)
    constructor
    · intro hk
      have : Assembled (fun _ : Unit => k) (fun _ _ => True) b := by
        obtain ⟨x, hx⟩ := hk
        exact ⟨(), x, hx.symm, trivial⟩
      obtain ⟨_, x', hx', _⟩ := h1.1 this
      exact ⟨x', hx'.symm⟩
    · intro hk
      have : Assembled (fun _ : Unit => k) (fun _ _ => True) b' := by
        obtain ⟨x, hx⟩ := hk
        exact ⟨(), x, hx.symm, trivial⟩
      obtain ⟨_, x', hx', _⟩ := h1.2 this
      exact ⟨x', hx'.symm⟩
  · intro h Y c Q
    exact replace_exact c Q b b' h

end Replacement

/-! ## Heterogeneous pooling: keyed pairs reconstruct automatically -/

section SigmaPair

/-- **Σ-pooling reconstructs.**  If two accounts carry their key `k` in a Σ-type and differ only in
their key-dependent hidden states `S₁ k`, `S₂ k`, the pair account `Σ k, S₁ k × S₂ k` reconstructs every
key-matching pair: the shared witness is automatic.  (This is the generic shape of heterogeneous pooling
of members hidden behind a shared key; it is free *because* the key is carried, and says nothing when
the key is dropped.) -/
theorem reconstructs_sigmaPair {K : Type} (S₁ S₂ : K → Type) :
    Reconstructs (X₁ := Σ k, S₁ k) (X₂ := Σ k, S₂ k) (K := K) Sigma.fst Sigma.fst
      (fun w : Σ k, S₁ k × S₂ k => ⟨w.1, w.2.1⟩) (fun w => ⟨w.1, w.2.2⟩) := by
  rintro ⟨k, s₁⟩ ⟨k', s₂⟩ h
  cases h
  exact ⟨⟨k, s₁, s₂⟩, rfl, rfl⟩

end SigmaPair

end Cascade.Assembly.Compatibility
