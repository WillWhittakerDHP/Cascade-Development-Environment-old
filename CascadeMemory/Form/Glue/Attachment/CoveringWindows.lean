import CascadeMemory.Form.Glue.Attachment.Realization
import CascadeMemory.Form.Splits.Hull.LocalHull

/-!
# Local families on covers: the hull, a whole window, a single assignment

The canonical candidate of the family induced by `D` on windows `u` is the local hull of `D`.  When the
whole is among the windows, every compatible family has exactly one realization, whatever cycles the other
windows form: the whole contains each overlap, so it can serve as the parent of any window in `attach_leaf`.
A cycle among some of the windows is therefore no proof that a cover fails to glue.  When a nonempty family of
windows covers the constituents, the family induced by one complete assignment is realized by that assignment
alone; when every constituent can vary, it is arbitrary sets of assignments that need a whole window
(`separates_iff_effective`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Attachment

open Windows.JoinDependency (res)

variable {P : Type} {V : P → Type}

theorem canon_range_familyOf {J : Type} (u : J → Set P) (D : Set (∀ p, V p)) :
    canon (Set.range u) (familyOf D) = Splits.LocalHull.H u D := by
  ext g
  simp only [canon, Set.forall_mem_range]
  exact forall_congr' fun j => exists_congr fun d => and_congr_right fun _ =>
    eq_comm.trans (Splits.LocalHull.proj_eq_iff _ _ _)

theorem realized_iff_eq_canon_of_univ_mem {C : Set (Set P)} {e : ∀ U : Set P, Set (Local V U)}
    (hC : Set.univ ∈ C) (hc : Compatible C e) (G : Set (∀ p, V p)) :
    Realized C e G ↔ G = canon C e := by
  have key : Realized C e {g | res Set.univ g ∈ e Set.univ} := fun U hU => by
    ext s
    constructor
    · intro hs
      obtain ⟨t, ht, h⟩ := (hc U hU _ hC).subset ⟨s, hs, rfl⟩
      exact ⟨fun p => t ⟨p, trivial⟩, ht, funext fun p => congrFun h ⟨p, p.2, trivial⟩⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨t, ht, h⟩ := (hc U hU _ hC).superset ⟨_, hg, rfl⟩
      have : t = res U g := funext fun p => congrFun h ⟨p, p.2, trivial⟩
      exact this ▸ ht
  have inj : Function.Injective (res (V := V) Set.univ) :=
    fun g g' h => funext fun p => congrFun h ⟨p, trivial⟩
  have hK := realizable_iff_canon.1 ⟨_, key⟩
  exact ⟨fun h => inj.image_injective ((h _ hC).symm.trans (hK _ hC)), fun h => h ▸ hK⟩

theorem realized_familyOf_singleton_iff {C : Set (Set P)} (hne : C.Nonempty) (hcov : ⋃₀ C = Set.univ)
    (g : ∀ p, V p) (G : Set (∀ p, V p)) : Realized C (familyOf {g}) G ↔ G = {g} := by
  refine ⟨(unique_realization_iff C {g}).2 ⟨Set.Subset.antisymm (fun h hh => funext fun p => ?_) ?_, ?_⟩ G,
    fun h => h ▸ fun _ _ => rfl⟩
  · obtain ⟨U, hU, hp⟩ := hcov.superset (Set.mem_univ p)
    obtain ⟨_, rfl, h⟩ := hh U hU
    exact (congrFun h ⟨p, hp⟩).symm
  · exact fun h hh U _ => ⟨h, hh, rfl⟩
  · exact fun _ _ => hne.imp fun _ hU => ⟨hU, fun _ hh _ => by simp_all⟩

end Cascade.Form.Glue.Attachment
