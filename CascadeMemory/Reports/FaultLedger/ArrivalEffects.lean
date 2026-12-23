import CascadeMemory.Reports.FaultLedger.Ledger

/-!
# Where the order of arrival enters an inquiry

Reports arrive one at a time.  What has arrived may decide

* which act is performed next (`next`), and the act may disturb what later acts read (`eff`);
* under which law a reading is filed (`law`);
* how a report is filed (`rep`): with which source it is labelled, as when messages delivered together could fail
  together, and whether it still counts, as when an earlier report on the same day prevails.

`entries` runs the inquiry and `file` gives the labelled reports and readings for the fault ledger.  The laws and the way
of filing are arguments of `file`, so a finished inquiry can be filed again with others, say after a report or a law is
withdrawn.  The acts cannot be chosen again.  When reports and readings are filed in a way that ignores the order, two
arrival orders of the same reports give the same ledger if the same acts were performed with the same results
(`ledger_eq_of_performed_perm`), and so the same best explanations and answers, now and after any further reports
(`future_of_ledger_eq`).  So an order effect that such a refiling removes was there only because the filing followed the
order, and one that it leaves shows that other acts were performed or gave other results.
-/

set_option autoImplicit false

namespace Cascade.Reports.FaultLedger.ArrivalEffects

variable {X E Y W H σ : Type*} (next : List X → Option E) (read : E → W → Y) (eff : E → W → W)

/-- The inquiry from the physical state `w`, after the arrivals `p`: each arrival with those before it, and the act it
led to, if any, with its result. -/
def entries : W → List X → List X → List (List X × X × Option (E × Y))
  | _, _, [] => []
  | w, p, x :: l => (p, x, (next (p ++ [x])).map fun e => (e, read e w)) ::
      entries ((next (p ++ [x])).elim w (eff · w)) (p ++ [x]) l

/-- The acts performed, with their results. -/
def performed (w : W) (p l : List X) : List (E × Y) := (entries next read eff w p l).filterMap (·.2.2)

variable [DecidableEq Y] (reader : E → σ)

/-- A reading filed under the law `θ` is violated by the histories in which `θ` gives another result. -/
def filed (θ : E → H → Y) (q : E × Y) : LReport H σ := ⟨reader q.1, fun h => θ q.1 h != q.2⟩

/-- The file of the inquiry, when the filing of a report and the law for a reading may depend on what has arrived. -/
def file (rep : List X → X → LReport H σ) (law : List X → E → H → Y) (w : W) (p l : List X) : List (LReport H σ) :=
  (entries next read eff w p l).flatMap fun a =>
    rep a.1 a.2.1 :: (a.2.2.map (filed reader (law (a.1 ++ [a.2.1])))).toList

theorem ledger_eq_of_performed_perm [DecidableEq σ] (b : H → ℕ) (cost : σ → ℕ) (s : X → LReport H σ) (θ : E → H → Y)
    (w : W) {l l' : List X} (hl : l.Perm l')
    (hp : (performed next read eff w [] l).Perm (performed next read eff w [] l')) :
    ledger b cost (file next read eff reader (fun _ => s) (fun _ => θ) w [] l) =
      ledger b cost (file next read eff reader (fun _ => s) (fun _ => θ) w [] l') := by
  have key (l : List X) : ∀ w p, (file next read eff reader (fun _ => s) (fun _ => θ) w p l).Perm
      (l.map s ++ (performed next read eff w p l).map (filed reader θ)) := by
    induction l with
    | nil => exact fun _ _ => .refl _
    | cons x l ih =>
      intro w p
      have := ih ((next (p ++ [x])).elim w (eff · w)) (p ++ [x])
      simp only [file, performed, entries, List.flatMap_cons, List.map_cons, List.cons_append] at this ⊢
      refine .cons _ ?_
      revert this
      cases next (p ++ [x]) with
      | none => exact fun this => by simpa using this
      | some e => exact fun this => by simpa using (this.cons _).trans List.perm_middle.symm
  exact ledger_perm b cost ((key l w []).trans (((hl.map _).append (hp.map _)).trans (key l' w []).symm))

end Cascade.Reports.FaultLedger.ArrivalEffects
