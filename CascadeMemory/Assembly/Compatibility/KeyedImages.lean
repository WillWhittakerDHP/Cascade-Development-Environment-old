import CascadeMemory.Assembly.Compatibility.CompatibleAssembly
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Setoid.Basic
import Mathlib.Logic.Relation

/-!
# Rejoining two images along a key

An index type carries a key and two attributes `f`, `g`.  The images of `(key, f)` and of `(key, g)` rejoin to the
pairs `(p, q)` that occur with a common key value.  The rejoin always contains the joint image of `f` and `g`
(`joint_le_rejoin`).

* It is the joint image iff indices with one key can be mixed (`rejoin_eq_joint_iff`): the kernel of the key is
  contained in the composite of the kernels of `f` and `g` (`mixes_iff_ker`).
* With the key kept, the triples rejoin to exactly the occurring ones iff `MixingClosed` holds
  (`keyed_rejoin_iff_mixingClosed`), which is `Mixes` for the attributes `(key, f)` and `g` (`mixingClosed_iff_mixes`).
  It implies `Mixes`, and is equivalent to it when the key is a function of `f`.
* `Mixes` passes to finer keys (`Mixes.of_finer`), `MixingClosed` does not
  (`Examples.Parity.mixingClosed_not_of_finer`), and two keys that mix need not have a common coarsening that does
  (`Examples.TwoKeys.no_common_coarsening`).
* Two indices with one key whose rejoined triple is the triple of some index are always equal iff `(key, f)` and
  `(key, g)` are both injective (`singleOrigin_iff`); this too passes to finer keys (`SingleOrigin.of_finer`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Compatibility.KeyedImages

universe u v w x y

variable {O : Type u} {K : Type v} {K' : Type w} {X : Type x} {Y : Type y}

/-- The pairs of values taken by one index. -/
def Joint (f : O → X) (g : O → Y) (p : X) (q : Y) : Prop := ∃ o, f o = p ∧ g o = q

/-- The pairs of values that occur, possibly at different indices, with a common key value. -/
def Rejoin (key : O → K) (f : O → X) (g : O → Y) (p : X) (q : Y) : Prop :=
  ∃ k, Joint key f k p ∧ Joint key g k q

/-- For any two indices with one key, some index has the first attribute of the one and the second attribute of the
other.  Its key is free, unlike in `MixingClosed`. -/
def Mixes (key : O → K) (f : O → X) (g : O → Y) : Prop :=
  ∀ o o', key o = key o' → ∃ o'', f o'' = f o ∧ g o'' = g o'

theorem rejoin_iff (key : O → K) (f : O → X) (g : O → Y) (p : X) (q : Y) :
    Rejoin key f g p q ↔ ∃ o o', key o = key o' ∧ f o = p ∧ g o' = q :=
  ⟨fun ⟨_, ⟨o, h, hf⟩, o', h', hg⟩ => ⟨o, o', h.trans h'.symm, hf, hg⟩,
    fun ⟨o, o', h, hf, hg⟩ => ⟨key o, ⟨o, rfl, hf⟩, o', h.symm, hg⟩⟩

theorem joint_le_rejoin (key : O → K) (f : O → X) (g : O → Y) : Joint f g ≤ Rejoin key f g :=
  fun _ _ ⟨o, hf, hg⟩ => ⟨key o, ⟨o, rfl, hf⟩, o, rfl, hg⟩

theorem rejoin_eq_joint_iff (key : O → K) (f : O → X) (g : O → Y) :
    Rejoin key f g = Joint f g ↔ Mixes key f g := by
  refine ⟨fun h o o' hk => ?_, fun h => le_antisymm (fun p q hr => ?_) (joint_le_rejoin key f g)⟩
  · exact h.le _ _ ((rejoin_iff key f g _ _).2 ⟨o, o', hk, rfl, rfl⟩)
  · obtain ⟨o, o', hk, rfl, rfl⟩ := (rejoin_iff key f g p q).1 hr
    exact h o o' hk

theorem mixes_iff_ker (key : O → K) (f : O → X) (g : O → Y) :
    Mixes key f g ↔ ∀ o o', Setoid.ker key o o' → Relation.Comp (Setoid.ker f) (Setoid.ker g) o o' :=
  forall₃_congr fun _ _ _ => exists_congr fun _ => and_congr_left fun _ => eq_comm

theorem mixingClosed_iff_mixes (key : O → K) (f : O → X) (g : O → Y) :
    MixingClosed key f g ↔ Mixes key (fun o => (key o, f o)) g :=
  forall₃_congr fun _ _ _ => exists_congr fun _ => by rw [Prod.mk.injEq, and_assoc]

theorem keyed_rejoin_iff_mixingClosed (key : O → K) (f : O → X) (g : O → Y) :
    (∀ k p q, Joint key f k p ∧ Joint key g k q ↔ ∃ o, key o = k ∧ f o = p ∧ g o = q) ↔
      MixingClosed key f g := by
  constructor
  · intro h o o' hk
    exact (h (key o) (f o) (g o')).1 ⟨⟨o, rfl, rfl⟩, o', hk.symm, rfl⟩
  · refine fun h k p q => ⟨?_, fun ⟨o, hk, hf, hg⟩ => ⟨⟨o, hk, hf⟩, o, hk, hg⟩⟩
    rintro ⟨⟨o, rfl, rfl⟩, o', hk, rfl⟩
    exact h o o' hk.symm

theorem mixes_of_mixingClosed {key : O → K} {f : O → X} {g : O → Y} (h : MixingClosed key f g) : Mixes key f g :=
  fun o o' hk => (h o o' hk).imp fun _ => And.right

theorem mixingClosed_iff_mixes_of_factorsThrough {key : O → K} {f : O → X} (g : O → Y)
    (hf : Function.FactorsThrough key f) : MixingClosed key f g ↔ Mixes key f g :=
  ⟨mixes_of_mixingClosed, fun h o o' hk => (h o o' hk).imp fun _ e => ⟨hf e.1, e⟩⟩

/-! ## Changing the key and the index type -/

theorem Mixes.of_finer {key : O → K} {key' : O → K'} {f : O → X} {g : O → Y} (h : Mixes key f g)
    (hk : Function.FactorsThrough key key') : Mixes key' f g :=
  fun o o' e => h o o' (hk e)

theorem mixes_comp_iff {O' : Type*} {d : O' → O} (hd : Function.Surjective d) (key : O → K) (f : O → X) (g : O → Y) :
    Mixes (key ∘ d) (f ∘ d) (g ∘ d) ↔ Mixes key f g := by
  simp only [Mixes, Function.comp_apply, hd.forall, hd.exists]

theorem mixingClosed_comp_iff {O' : Type*} {d : O' → O} (hd : Function.Surjective d) (key : O → K) (f : O → X)
    (g : O → Y) : MixingClosed (key ∘ d) (f ∘ d) (g ∘ d) ↔ MixingClosed key f g := by
  simp only [MixingClosed, Function.comp_apply, hd.forall, hd.exists]

/-! ## One origin -/

/-- If the triple rejoined from two indices with one key is the triple of some index, the two indices are equal. -/
def SingleOrigin (key : O → K) (f : O → X) (g : O → Y) : Prop :=
  ∀ o o', key o = key o' → (∃ i, key i = key o ∧ f i = f o ∧ g i = g o') → o = o'

theorem singleOrigin_iff (key : O → K) (f : O → X) (g : O → Y) :
    SingleOrigin key f g ↔
      Function.Injective (fun o => (key o, f o)) ∧ Function.Injective (fun o => (key o, g o)) := by
  constructor
  · refine fun h => ⟨fun o o' e => ?_, fun o o' e => ?_⟩ <;> obtain ⟨hk, he⟩ := Prod.ext_iff.1 e
    · exact h o o' hk ⟨o', hk.symm, he.symm, rfl⟩
    · exact h o o' hk ⟨o, rfl, rfl, he⟩
  · rintro ⟨hf, hg⟩ o o' hk ⟨i, h, h1, h2⟩
    exact (hf (Prod.ext h h1)).symm.trans (hg (Prod.ext (h.trans hk) h2))

theorem SingleOrigin.of_finer {key : O → K} {key' : O → K'} {f : O → X} {g : O → Y} (h : SingleOrigin key f g)
    (hk : Function.FactorsThrough key key') : SingleOrigin key' f g :=
  fun o o' e ⟨i, hi, he⟩ => h o o' (hk e) ⟨i, hk hi, he⟩

/-! ## Two bits and their parity as a key -/

namespace Examples.Parity

/-- The key is the parity of the two attributes. -/
theorem mixes_not_mixingClosed :
    Mixes (fun o : Bool × Bool => xor o.1 o.2) Prod.fst Prod.snd ∧
      ¬ MixingClosed (fun o : Bool × Bool => xor o.1 o.2) Prod.fst Prod.snd := by
  unfold Mixes MixingClosed
  decide

theorem mixingClosed_not_of_finer :
    MixingClosed (fun _ : Bool × Bool => ()) Prod.fst Prod.snd ∧
      ¬ MixingClosed (fun o : Bool × Bool => xor o.1 o.2) Prod.fst Prod.snd ∧
      MixingClosed (id : Bool × Bool → Bool × Bool) Prod.fst Prod.snd := by
  unfold MixingClosed
  decide

end Examples.Parity

/-! ## Two keys without a common coarsening that mixes -/

namespace Examples.TwoKeys

def f : Fin 4 → Fin 2 := ![0, 0, 0, 1]
def g : Fin 4 → Fin 3 := ![0, 1, 2, 0]
def key₁ : Fin 4 → Fin 3 := ![0, 0, 1, 2]
def key₂ : Fin 4 → Fin 2 := ![0, 1, 1, 0]

theorem no_common_coarsening :
    MixingClosed key₁ f g ∧ MixingClosed key₂ f g ∧
      ∀ (K : Type u) (key : Fin 4 → K), Function.FactorsThrough key key₁ → Function.FactorsThrough key key₂ →
        ¬ Mixes key f g := by
  refine ⟨by unfold MixingClosed; decide, by unfold MixingClosed; decide, fun K key h₁ h₂ h => ?_⟩
  obtain ⟨o, ho⟩ := h 3 1 ((h₂ (show key₂ 3 = key₂ 0 from rfl)).trans (h₁ (show key₁ 0 = key₁ 1 from rfl)))
  revert o
  decide

end Examples.TwoKeys

end Cascade.Assembly.Compatibility.KeyedImages
