import CascadeMemory.Reference.Identity.SameCandidate

/-!
# Identifying two subjects whose organizations are constrained

`identification_alone_conservative` is about the family of all cases.  Here the cases are restricted beforehand: the
subject of `α` has an organization in `P`, that of `β` one in `R`.  Accepting that they are one subject leaves the
organizations in `P ∩ R` (`field_organization`).  So a question `g` about the organization of `α`'s subject has the
answers `g '' P` before and `g '' (P ∩ R)` after, and co-designation alone settles which organization obtains only if
the constraints have just one in common.
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity

open Cascade.Answer

/-- The organization of a subject is its value on every subject-level kind, `fun k => c.v k s`. -/
theorem field_organization {S H K : Type} (sub : K → Bool) {α β : H} (hαβ : α ≠ β) (s : S) (P : Set (K → Bool))
    {R : Set (K → Bool)} (hR : R.Nonempty) :
    let Γ : Set (Case H K) := {c | (fun k => c.v k (c.σ α)) ∈ P ∧ (fun k => c.v k (c.σ β)) ∈ R}
    let accepting := Support.fam Γ (premD sub [⟨s, .same α β⟩])
    Field (accepting ∅) (fun c k => c.v k (c.σ α)) = P ∧ Field (accepting {s}) (fun c k => c.v k (c.σ α)) = P ∩ R := by
  classical
  intro Γ accepting
  refine ⟨Set.Subset.antisymm ?_ fun f hf => ?_, Set.Subset.antisymm ?_ fun f hf => ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact hc.1.1
  · obtain ⟨g, hg⟩ := hR
    exact ⟨⟨fun h => if h = α then 0 else 1, fun k n => if n = 0 then f k else g k, fun _ _ => false⟩,
      by simp [accepting, Support.fam, Γ, hf, hg, hαβ.symm], by simp⟩
  · rintro _ ⟨c, hc, rfl⟩
    have e : c.σ α = c.σ β := hc.2 s rfl _ (List.mem_singleton_self _) rfl
    exact ⟨hc.1.1, by simpa only [e] using hc.1.2⟩
  · exact ⟨⟨fun _ => 0, fun k _ => f k, fun _ _ => false⟩, ⟨hf, by simp [premD, satD]⟩, rfl⟩

end Cascade.Reference.Identity
