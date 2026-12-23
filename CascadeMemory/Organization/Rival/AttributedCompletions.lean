import CascadeMemory.Organization.Rival.OneConnection
import CascadeMemory.Organization.Rival.PossibleAnswers.AttributeSentences

/-!
# When an attributed completion is a translated situation with its perspectives

`OneConnection.exists_homEquiv` says which completions are translated situations up to homomorphic equivalence.  With
attributes one more condition is wanted: the attributes of owned leaves come from one value per owner that obeys the
selected premises, and a leaf without an owner has none beyond those of some owned leaf (`Attributed`).  Every
translated situation with its perspectives meets it (`attributed_J`), and every completion meeting all three
conditions is homomorphically equivalent, attributes included, to such a situation of the same premise selection
(`exists_homEquiv_attr`).  So what presentations lack is the single connection, connection of the open interior, and
one lawful value of the perspectives per owner.
-/

set_option autoImplicit false

namespace Cascade.Organization.Rival.OneConnection

open Cascade.Language Cascade.Language.Completions _root_.Form
open _root_.Organization.Rival Organization.Integrated Organization.Language.RivalTranslation
open PossibleAnswers.AttributeSentences

/-- The attributes of a portion that is in `S` or not and has an assembly class, numbered as in `attrOf`. -/
def attrVal (v : Bool × AClass) : ℕ → Prop
  | 0 => v.1 = true
  | 1 => v.2 = .body
  | 2 => v.2 = .liner
  | 3 => v.2 = .ext
  | _ => False

/-- The attributes `α` of `G` give each owner `o` one value `v o`, shared by all its leaves; for a leaf
without an owner, some owned leaf has all its attributes.  The values obey the selected premises: a connection ends in `S`, `p₁` (3)
is outside `S`, the open interior (5) is liner, and class and `S` obey the cross law. -/
structure Attributed (T : Prem) (G : Comp) (α : ℕ → ℕ → Prop) (v : ℕ → Bool × AClass) : Prop where
  owned : ∀ a ∈ G.leaves, ∀ o, G.owner a = some o → ∀ k, α k a ↔ attrVal (v o) k
  unowned : ∀ a ∈ G.leaves, G.owner a = none → ∃ b ∈ G.leaves, G.owner b ≠ none ∧ ∀ k, α k a → α k b
  outEv : T.outEv = true → ∀ e ∈ G.E, α 0 e.2
  persp : T.persp = true → (v 3).1 = false
  interior : T.interior = true → (v 5).2 = .liner
  cross : T.cross = true → ∀ o, Cross (v o).2 (v o).1

theorem attrOf_iff (s : Sit) (k a : ℕ) : attrOf s k a ↔ attrVal (s.inS (portionOf a), s.cls (portionOf a)) k := by
  match k with
  | 0 | 1 | 2 | 3 | _ + 4 => exact Iff.rfl

theorem owner_J {s : Sit} {a : ℕ} (ha : a ∈ (J s).leaves) :
    ∃ o, (J s).owner a = some o ∧ (o = 1 ∧ portionOf a = 3 ∨ o = refOf (portionOf a) ∧ (portionOf a = 0 ∨
      portionOf a = 1 ∨ portionOf a = s.land)) := by
  have ha : a ∈ [1, 10, 11, leafOf s.land] := ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨1, by simp [J, Gl], .inl ⟨rfl, rfl⟩⟩
  · exact ⟨3, by simp [J, Gl], .inr ⟨rfl, .inl rfl⟩⟩
  · exact ⟨4, by simp [J, Gl], .inr ⟨rfl, .inr (.inl rfl)⟩⟩
  · exact ⟨_, Gl_owner_leaf _, .inr (by simp [portionOf_leafOf])⟩

theorem attributed_J {T : Prem} {s : Sit} (hs : s ∈ ΓT T) : ∃ v, Attributed T (J s) (attrOf s) v := by
  obtain ⟨hl, hc, ho, hp, hi, hx⟩ := hs
  let p (o : ℕ) : ℕ := if o = 1 then 3 else if o = 3 then 0 else if o = 4 then 1 else if refOf s.land = 5 then s.land else 2
  refine ⟨fun o => (s.inS (p o), s.cls (p o)), ⟨fun a ha o hoa k => ?_, fun a ha hn => ?_, fun h e he => ?_, hp, fun h => ?_,
    fun h o => hx h _⟩⟩
  · obtain ⟨o', ho', h⟩ := owner_J ha
    obtain rfl := Option.some.inj (ho'.symm.trans hoa)
    have : p o' = portionOf a := by
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h | h | h⟩
      · simp [p, h]
      · simp [p, h, refOf]
      · simp [p, h, refOf]
      · rw [h]; unfold p refOf; split_ifs <;> simp_all
    rw [attrOf_iff, this]
  · obtain ⟨o, ho, -⟩ := owner_J ha
    simp [ho] at hn
  · obtain rfl := List.mem_singleton.1 he
    exact (attrOf_iff s 0 _).2 (by rw [portionOf_leafOf]; exact hc ▸ ho h)
  · refine hi h _ ?_
    simp only [p, refOf]
    unfold Named
    split_ifs <;> simp_all

/-- Homomorphisms of completions keep the owners. -/
theorem owner_map (T : Prem) {G H : Comp} (hG : (τ T).Completes G) (hH : (τ T).Completes H)
    (f : Hom (compInterp (τ T) G) (compInterp (τ T) H)) {a o : ℕ} (ha : a ∈ G.leaves) (ho : G.owner a = some o) :
    H.owner (f.toFun a) = some o := by
  obtain ⟨u1, u3, u4, u5⟩ := ups_eq T
  obtain ⟨hm, o', ho', h⟩ := f.holds (.den o) [a] ⟨ha, o, ho, (τ T).self_mem_ups o⟩
  rw [ho']
  rcases holders_eq T o (hG.own a ha o ho).1 with rfl | rfl | rfl | rfl <;>
    rcases holders_eq T o' (hH.own _ hm o' ho').1 with rfl | rfl | rfl | rfl <;> simp_all

theorem exists_homEquiv_attr (T : Prem) {G : Comp} {α : ℕ → ℕ → Prop} {v : ℕ → Bool × AClass} (hG : (τ T).Completes G)
    (h1 : ∃! e, e ∈ G.E) (h5 : InteriorConnected G) (hα : Attributed T G α v) :
    ∃ s ∈ ΓT T, HomEquiv (attrInterp (τ T) (J s) (attrOf s)) (attrInterp (τ T) G α) := by
  classical
  obtain ⟨s, hs, ⟨f⟩, ⟨g⟩⟩ := exists_homEquiv T hG h1 h5
  have hJ := J_completes T hs
  let w (n : ℕ) : Bool × AClass := v (if n = 3 then 1 else refOf n)
  let s' : Sit := ⟨s.land, s.readout, (w s.land).1, fun n => (w n).1, fun n => (w n).2, s.leak⟩
  have hw {a : ℕ} (ha : a ∈ (J s).leaves) {o : ℕ} (ho : (J s).owner a = some o) (k : ℕ) :
      attrOf s' k a ↔ attrVal (v o) k := by
    obtain ⟨o', ho', h⟩ := owner_J ha
    obtain rfl := Option.some.inj (ho'.symm.trans ho)
    rw [attrOf_iff]
    have : w (portionOf a) = v o' := by
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · simp [w, h]
      · have : portionOf a ≠ 3 := by have := hs.1; omega
        simp [w, this]
    rw [← this]
  have edge : (f.toFun 1, f.toFun (leafOf s.land)) ∈ G.E := f.holds .edge [1, leafOf s.land] (List.mem_singleton_self _)
  have hland : leafOf s.land ∈ (J s).leaves := by simp [J, Gl]
  have oq : G.owner (f.toFun 1) = some 1 := owner_map T hJ hG f (by simp [J, Gl]) (by simp [J, Gl])
  have ol : G.owner (f.toFun (leafOf s.land)) = some (refOf s.land) := owner_map T hJ hG f hland (Gl_owner_leaf _)
  have hs' : s' ∈ ΓT T := by
    refine ⟨hs.1, rfl, fun h => ?_, hα.persp, fun h n hn => ?_, fun h x => hα.cross h _⟩
    · have := (hα.owned _ (hG.edges _ edge).2 _ ol 0).1 (hα.outEv h _ edge)
      have h3 : s.land ≠ 3 := hs.1
      simpa [s', w, h3, attrVal, OutEv] using this
    · have : (if n = 3 then 1 else refOf n) = 5 := by
        unfold Named at hn; unfold refOf; split_ifs <;> simp_all
      simp only [s', w, this]; exact hα.interior h
  -- an unowned leaf is first sent to an owned one with its attributes
  have hr (a : ℕ) : ∃ b, (a ∈ G.leaves → b ∈ G.leaves ∧ G.owner b ≠ none ∧ ∀ k, α k a → α k b) ∧
      (G.owner a ≠ none → b = a) := by
    by_cases h : G.owner a = none
    · by_cases ha : a ∈ G.leaves
      · obtain ⟨b, hb⟩ := hα.unowned a ha h
        exact ⟨b, fun _ => hb, fun h' => absurd h h'⟩
      · exact ⟨a, fun h => absurd h ha, fun _ => rfl⟩
    · exact ⟨a, fun ha => ⟨ha, h, fun _ h => h⟩, fun _ => rfl⟩
  choose r hr1 hr2 using hr
  let g' : Hom (compInterp (τ T) G) (compInterp (τ T) (J s)) :=
    { toFun := fun a => g.toFun (r a)
      dom := fun _ a ha => g.dom .leaf _ (hr1 a ha).1
      const := fun _ _ h => by cases h
      holds := fun c es h => by
        match c, es, h with
        | .edge, [a, b], h =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h1.unique h edge)
          have := g.holds .edge _ h
          simpa [hr2 _ (oq ▸ Option.some_ne_none _), hr2 _ (ol ▸ Option.some_ne_none _)] using this
        | .den x, [a], h =>
          obtain ⟨-, o, ho, -⟩ := id h
          have := g.holds (.den x) [a] h
          simpa [hr2 a (ho ▸ Option.some_ne_none _)] using this }
  refine ⟨s', hs', ⟨attrHom (P := τ T) (G := J s') f fun k a ha h => ?_⟩, ⟨attrHom (P := τ T) (G' := J s') g' fun k a ha h => ?_⟩⟩
  · obtain ⟨o, ho, -⟩ := owner_J ha
    exact (hα.owned _ (f.dom .leaf a ha) o (owner_map T hJ hG f ha ho) k).2 ((hw ha ho k).1 h)
  · obtain ⟨hb, hn, h'⟩ := hr1 a ha
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hn
    exact (hw (g.dom .leaf _ hb) (owner_map T hG hJ g hb ho) k).2 ((hα.owned _ hb o ho k).1 (h' k h))

end Cascade.Organization.Rival.OneConnection
