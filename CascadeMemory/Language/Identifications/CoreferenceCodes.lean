import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Codes for tokens that keep co-reference within each world

In each world `w` of a supplied family a description `d` denotes the token `δ w d`, or nothing.  Replacing tokens by
codes, the same way in every world, keeps the answer to "do `d` and `e` denote one token?" for all `w`, `d`, `e` iff
the code is a proper colouring of the graph that joins two tokens denoted together in some world
(`keeps_coreference_iff`).  So the least number of codes is the chromatic number of that graph.  Questions that name a
token or compare worlds need not survive.
-/

set_option autoImplicit false

namespace Cascade.Language.Identifications

variable {W D B K : Type*}

/-- Two distinct tokens are joined when some world has a description of each. -/
def denotedTogether (δ : W → D → Option B) : SimpleGraph B where
  Adj b c := b ≠ c ∧ ∃ w d e, δ w d = some b ∧ δ w e = some c
  symm := ⟨fun _ _ ⟨h, w, d, e, hd, he⟩ => ⟨h.symm, w, e, d, he, hd⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem keeps_coreference_iff (δ : W → D → Option B) (f : B → K) :
    (∀ w d e, (∃ k, (δ w d).map f = some k ∧ (δ w e).map f = some k) ↔ ∃ b, δ w d = some b ∧ δ w e = some b) ↔
      ∃ c : (denotedTogether δ).Coloring K, ⇑c = f := by
  constructor
  · refine fun h => ⟨.mk f ?_, rfl⟩
    rintro b c ⟨hbc, w, d, e, hd, he⟩ hf
    obtain ⟨a, ha, ha'⟩ := (h w d e).1 ⟨f b, by simp [hd], by simp [he, hf]⟩
    exact hbc (Option.some_injective _ (hd.symm.trans (ha.trans (ha'.symm.trans he))))
  · rintro ⟨c, rfl⟩ w d e
    refine ⟨fun ⟨k, hd, he⟩ => ?_, fun ⟨b, hd, he⟩ => ⟨c b, by simp [hd], by simp [he]⟩⟩
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hd
    obtain ⟨b', hb', h⟩ := Option.map_eq_some_iff.1 he
    obtain rfl : b' = b := by_contra fun hne => c.valid ⟨hne, w, e, d, hb', hb⟩ h
    exact ⟨b', hb, hb'⟩

end Cascade.Language.Identifications
