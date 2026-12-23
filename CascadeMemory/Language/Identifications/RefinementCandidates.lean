import CascadeMemory.Language.Identifications.DistributiveEncoding

/-!
# Where an inquiry might need common refinement

Three places in an inquiry about identity where common refinement of identifications could be required as an operation
beside merge.  None of them by itself requires it.

* Withdrawing an identifying ground is no operation on the merged identification, even for one known ground, a single
  pair: the merge does not say whether the rest identifies that pair as well (`no_withdrawal_on_merge`).
* The pairs identified in every admitted case are the common refinement `sInf G` of the cases, and pooling two families
  refines (`sInf_union`).  Restricting the cases by evidence is no operation on that refinement
  (`no_restriction_on_refinement`).
* Which identifications two sources share is their common refinement, and pair flags answer it with "and" taken pair by
  pair (`Setoid.inf_iff_and`).  With that query alone there is no obstruction, which needs merge carried as well.
-/

set_option autoImplicit false

namespace Cascade.Language.Identifications.DistributiveEncoding

variable {α : Type*}

theorem no_withdrawal_on_merge {a b : α} (hab : a ≠ b) :
    ¬ ∃ W : Setoid α → Setoid α, ∀ g, W (pairSetoid a b ⊔ g) = g := by
  rintro ⟨W, hW⟩
  have h : (⊥ : Setoid α) = pairSetoid a b := (hW ⊥).symm.trans (by simpa using hW (pairSetoid a b))
  exact hab (h ▸ pair_rel a b : (⊥ : Setoid α) a b)

theorem no_restriction_on_refinement {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ¬ ∃ W : Setoid α → Setoid α, ∀ G : Set (Setoid α), W (sInf G) = sInf {r ∈ G | r a b} := by
  rintro ⟨W, hW⟩
  have hn : ¬ (⊥ : Setoid α) a b := hab
  have h1 : {r ∈ ({⊥, pairSetoid a b} : Set (Setoid α)) | r a b} = {pairSetoid a b} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨rfl | rfl, h⟩; exacts [(hn h).elim, rfl], by rintro rfl; exact ⟨.inr rfl, pair_rel a b⟩⟩
  have h2 : {r ∈ ({⊥, ⊤} : Set (Setoid α)) | r a b} = {⊤} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨rfl | rfl, h⟩; exacts [(hn h).elim, rfl], by rintro rfl; exact ⟨.inr rfl, trivial⟩⟩
  have h := hW {⊥, ⊤}
  rw [h2, sInf_pair, bot_inf_eq, ← bot_inf_eq (pairSetoid a b), ← sInf_pair, hW, h1, sInf_singleton, sInf_singleton] at h
  have : pairSetoid a b b c := h ▸ trivial
  rcases this with h | ⟨h, -⟩ | ⟨-, h⟩
  exacts [hbc h, hab h.symm, hac h.symm]

end Cascade.Language.Identifications.DistributiveEncoding
