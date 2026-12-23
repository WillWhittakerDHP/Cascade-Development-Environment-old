import CascadeMemory.Inquiry.Menus.Preservation

/-!
# Naming that carries evidence

If a question may be named only in some cases, its name is evidence about the case.  Dominating the
guarantees that hold on all cases still secures every menu guaranteed on all cases.  It is not necessary
for that, and it does not secure the menus C can answer only because of what the name tells.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Menus.Preservation

variable {P R Q Case Z : Type*}

/-- The questions answered correctly after procedure `p`, when question `q` is named only in the cases
`G q`.  `W p` holds the answer functions that continuations after `p` can realize, and `target q` is the
correct answer.  Naming is evidence-free when every `G q` is the set of all admitted cases. -/
def guaranteed (W : P → Set (Case → Z)) (target : Q → Case → Z) (G : Q → Set Case) (p : P) : Set Q :=
  {q | ∃ w ∈ W p, Set.EqOn w (target q) (G q)}

theorem Preserves.of_all_cases {WC : P → Set (Case → Z)} {WD : R → Set (Case → Z)}
    {target : Q → Case → Z} {G : Q → Set Case}
    (h : Preserves Set.univ (guaranteed WC target fun _ => Set.univ)
      (guaranteed WD target fun _ => Set.univ)) :
    Preserves Set.univ (guaranteed WC target fun _ => Set.univ) (guaranteed WD target G) :=
  fun M _ hM => (h M trivial hM).imp fun _ hr _ hq =>
    (hr hq).imp fun _ hw => ⟨hw.1, hw.2.mono (Set.subset_univ _)⟩

/-- The converse fails: if "is it so?" is asked only when it is so, the constant "yes" suffices. -/
theorem not_all_cases_of_preserves :
    let WC : Unit → Set (Bool → Bool) := fun _ => Set.univ
    let WD : Unit → Set (Bool → Bool) := fun _ => Set.range (Function.const Bool)
    let target : Unit → Bool → Bool := fun _ => id
    Preserves Set.univ (guaranteed WC target fun _ => Set.univ) (guaranteed WD target fun _ => {true}) ∧
      ¬ Preserves Set.univ (guaranteed WC target fun _ => Set.univ)
        (guaranteed WD target fun _ => Set.univ) := by
  simp only [preserves_univ_iff, guaranteed]
  refine ⟨fun _ => ⟨(), fun _ _ => ⟨_, ⟨true, rfl⟩, by simp [Set.EqOn]⟩⟩, fun h => ?_⟩
  obtain ⟨_, h⟩ := h ()
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := h (show () ∈ _ from ⟨id, trivial, fun _ _ => rfl⟩)
  exact Bool.false_ne_true ((hb (Set.mem_univ false)).symm.trans (hb (Set.mem_univ true)))

/-- C's record separates case `0` from the other two and D's separates none.  Neither answers "is it
case `1`?" on all cases, but C does when it is asked only in cases `0` and `1`. -/
theorem all_cases_not_sufficient :
    let WC : Unit → Set (Fin 3 → Bool) := fun _ => {w | w 1 = w 2}
    let WD : Unit → Set (Fin 3 → Bool) := fun _ => Set.range (Function.const (Fin 3))
    let target : Unit → Fin 3 → Bool := fun _ c => decide (c = 1)
    Preserves Set.univ (guaranteed WC target fun _ => Set.univ) (guaranteed WD target fun _ => Set.univ) ∧
      ¬ Preserves Set.univ (guaranteed WC target fun _ => {0, 1}) (guaranteed WD target fun _ => {0, 1}) := by
  simp only [preserves_univ_iff, guaranteed]
  refine ⟨fun _ => ⟨(), ?_⟩, fun h => ?_⟩
  · rintro _ ⟨w, hw, h⟩
    have h1 := h (Set.mem_univ 1); have h2 := h (Set.mem_univ 2)
    simp_all
  · obtain ⟨_, h⟩ := h ()
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := h (show () ∈ _ from
      ⟨fun c => decide (c ≠ 0), by simp, by simp [Set.EqOn]⟩)
    have h0 := hb (show (0 : Fin 3) ∈ _ by simp); have h1 := hb (show (1 : Fin 3) ∈ _ by simp)
    simp_all

end Cascade.Inquiry.Menus.Preservation
