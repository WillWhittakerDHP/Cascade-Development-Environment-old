import CascadeMemory.Organization.Occupancy.DatedResolution

/-!
# Misreading the address of a report

A report is addressed to a role or to a constituent, and to one quantity there.  When there are at least
two values, reading it at another address imposes the same constraint, under every assignment of values,
iff both addresses name one bearer and one quantity (`sameConstraint_iff`; this is the case of a single
allowed value of `sameClaim_iff` in `Organization.Occupancy.ReadingClaims`).  So a misreading can be wrong
while the organization is fixed: a set-point register read for the compartment is one.  When there are
also at least two constituents, a misreading that is harmless in the present organization is exposed by
some other one (`forall_sameConstraint_iff_eq`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.Misaddressing

variable {R K Q V : Type}

/-- The value found at an address: quantity `a.2` of the constituent `a.1` names, directly or as the
occupant of a role under `occ`.  A role may be a position, or a port with the source wired to it as
occupant; the state of the channel that delivers a report is a further reading, at the channel's address. -/
def reading (occ : R → K) (c : K → Q → V) (a : (R ⊕ K) × Q) : V := c (Sum.elim occ id a.1) a.2

theorem sameConstraint_iff [Nontrivial V] (occ : R → K) (a b : (R ⊕ K) × Q) (v : V) :
    (∀ c, reading occ c a = v ↔ reading occ c b = v) ↔
      Sum.elim occ id a.1 = Sum.elim occ id b.1 ∧ a.2 = b.2 := by
  have := DatedResolution.core_separation (Set.univ : Set Unit)
    (fun _ => (Sum.elim occ id a.1, a.2)) (fun _ => (Sum.elim occ id b.1, b.2)) v
  simp only [Set.mem_univ, forall_const, Prod.mk.injEq] at this
  rw [← this]
  exact ⟨fun h c _ => h fun k q => c () (k, q), fun h c => h (fun _ p => c p.1 p.2) ()⟩

theorem forall_sameConstraint_iff_eq [Nontrivial K] [Nontrivial V] (a b : (R ⊕ K) × Q) (v : V) :
    (∀ (occ : R → K) (c : K → Q → V), reading occ c a = v ↔ reading occ c b = v) ↔ a = b := by
  classical
  refine ⟨fun h => ?_, fun h _ _ => by rw [h]⟩
  simp only [sameConstraint_iff] at h
  obtain ⟨k₀⟩ : Nonempty K := inferInstance
  refine Prod.ext ?_ (h fun _ => k₀).2
  replace h := fun occ => (h occ).1
  rcases a with ⟨r | k, _⟩ <;> rcases b with ⟨r' | k', _⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at h ⊢
  · by_contra hr
    obtain ⟨k₁, hk⟩ := exists_ne k₀
    exact hk (by simpa [show r' ≠ r from fun e => hr (e ▸ rfl)] using h (Function.update (fun _ => k₀) r k₁))
  · obtain ⟨k₁, hk⟩ := exists_ne k'
    exact absurd (h fun _ => k₁) hk
  · obtain ⟨k₁, hk⟩ := exists_ne k
    exact absurd (h fun _ => k₁).symm hk
  · rw [h fun _ => k₀]

end Cascade.Organization.Occupancy.Misaddressing
